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
/-- Fully split scalar CSR row 135146, above 92401. -/
theorem row_135146 : ordinaryPi (FullData.A.row (135146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 92401) := ⟨Elkies28.K28R044.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135146 : Fin 149155) 92401
    Elkies28.K28R044.datum131.translatedRoot Elkies28.K28R044.datum132.translatedRoot Elkies28.K28R044.datum133.translatedRoot
    Elkies28.K28R044.datum131.exponent Elkies28.K28R044.datum132.exponent Elkies28.K28R044.datum133.exponent
    Elkies28.K28R044.datum131.root Elkies28.K28R044.datum132.root Elkies28.K28R044.datum133.root
    8948 8949 8950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum131 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum131 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum132 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum132 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum133 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum133 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135146) =
      [(8948, 2), (8949, 2), (8950, 2)])

/-- Fully split scalar CSR row 135147, above 92581. -/
theorem row_135147 : ordinaryPi (FullData.A.row (135147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 92581) := ⟨Elkies28.K28R044.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135147 : Fin 149155) 92581
    Elkies28.K28R044.datum145.translatedRoot Elkies28.K28R044.datum146.translatedRoot Elkies28.K28R044.datum147.translatedRoot
    Elkies28.K28R044.datum145.exponent Elkies28.K28R044.datum146.exponent Elkies28.K28R044.datum147.exponent
    Elkies28.K28R044.datum145.root Elkies28.K28R044.datum146.root Elkies28.K28R044.datum147.root
    8962 8963 8964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum145 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum145 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum146 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum146 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum147 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum147 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135147) =
      [(8962, 2), (8963, 2), (8964, 2)])

/-- Fully split scalar CSR row 135148, above 92671. -/
theorem row_135148 : ordinaryPi (FullData.A.row (135148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 92671) := ⟨Elkies28.K28R044.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135148 : Fin 149155) 92671
    Elkies28.K28R044.datum151.translatedRoot Elkies28.K28R044.datum152.translatedRoot Elkies28.K28R044.datum153.translatedRoot
    Elkies28.K28R044.datum151.exponent Elkies28.K28R044.datum152.exponent Elkies28.K28R044.datum153.exponent
    Elkies28.K28R044.datum151.root Elkies28.K28R044.datum152.root Elkies28.K28R044.datum153.root
    8968 8969 8970
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum151 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum151 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum152 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum152 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum153 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum153 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8970, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135148) =
      [(8968, 2), (8969, 2), (8970, 2)])

/-- Fully split scalar CSR row 135149, above 92737. -/
theorem row_135149 : ordinaryPi (FullData.A.row (135149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 92737) := ⟨Elkies28.K28R044.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135149 : Fin 149155) 92737
    Elkies28.K28R044.datum156.translatedRoot Elkies28.K28R044.datum157.translatedRoot Elkies28.K28R044.datum158.translatedRoot
    Elkies28.K28R044.datum156.exponent Elkies28.K28R044.datum157.exponent Elkies28.K28R044.datum158.exponent
    Elkies28.K28R044.datum156.root Elkies28.K28R044.datum157.root Elkies28.K28R044.datum158.root
    8973 8974 8975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum156 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum156 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum157 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum157 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum158 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum158 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135149) =
      [(8973, 2), (8974, 2), (8975, 2)])

/-- Fully split scalar CSR row 135150, above 92789. -/
theorem row_135150 : ordinaryPi (FullData.A.row (135150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 92789) := ⟨Elkies28.K28R044.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135150 : Fin 149155) 92789
    Elkies28.K28R044.datum163.translatedRoot Elkies28.K28R044.datum164.translatedRoot Elkies28.K28R044.datum165.translatedRoot
    Elkies28.K28R044.datum163.exponent Elkies28.K28R044.datum164.exponent Elkies28.K28R044.datum165.exponent
    Elkies28.K28R044.datum163.root Elkies28.K28R044.datum164.root Elkies28.K28R044.datum165.root
    8980 8981 8982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum163 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum163 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum164 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum164 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum165 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum165 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135150) =
      [(8980, 2), (8981, 2), (8982, 2)])

/-- Fully split scalar CSR row 135151, above 93053. -/
theorem row_135151 : ordinaryPi (FullData.A.row (135151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93053) := ⟨Elkies28.K28R044.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135151 : Fin 149155) 93053
    Elkies28.K28R044.datum178.translatedRoot Elkies28.K28R044.datum179.translatedRoot Elkies28.K28R044.datum180.translatedRoot
    Elkies28.K28R044.datum178.exponent Elkies28.K28R044.datum179.exponent Elkies28.K28R044.datum180.exponent
    Elkies28.K28R044.datum178.root Elkies28.K28R044.datum179.root Elkies28.K28R044.datum180.root
    8995 8996 8997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum178 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum178 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum179 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum179 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum180 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum180 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135151) =
      [(8995, 2), (8996, 2), (8997, 2)])

/-- Fully split scalar CSR row 135152, above 93083. -/
theorem row_135152 : ordinaryPi (FullData.A.row (135152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93083) := ⟨Elkies28.K28R044.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135152 : Fin 149155) 93083
    Elkies28.K28R044.datum183.translatedRoot Elkies28.K28R044.datum184.translatedRoot Elkies28.K28R044.datum185.translatedRoot
    Elkies28.K28R044.datum183.exponent Elkies28.K28R044.datum184.exponent Elkies28.K28R044.datum185.exponent
    Elkies28.K28R044.datum183.root Elkies28.K28R044.datum184.root Elkies28.K28R044.datum185.root
    9000 9001 9002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum183 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum183 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum184 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum184 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum185 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum185 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135152) =
      [(9000, 2), (9001, 2), (9002, 2)])

/-- Fully split scalar CSR row 135153, above 93307. -/
theorem row_135153 : ordinaryPi (FullData.A.row (135153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93307) := ⟨Elkies28.K28R044.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135153 : Fin 149155) 93307
    Elkies28.K28R044.datum198.translatedRoot Elkies28.K28R044.datum199.translatedRoot Elkies28.K28R045.datum000.translatedRoot
    Elkies28.K28R044.datum198.exponent Elkies28.K28R044.datum199.exponent Elkies28.K28R045.datum000.exponent
    Elkies28.K28R044.datum198.root Elkies28.K28R044.datum199.root Elkies28.K28R045.datum000.root
    9015 9016 9017
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum198 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum198 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum199 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum199 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum000 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum000 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9017, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135153) =
      [(9015, 2), (9016, 2), (9017, 2)])

/-- Fully split scalar CSR row 135154, above 93427. -/
theorem row_135154 : ordinaryPi (FullData.A.row (135154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93427) := ⟨Elkies28.K28R045.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135154 : Fin 149155) 93427
    Elkies28.K28R045.datum008.translatedRoot Elkies28.K28R045.datum009.translatedRoot Elkies28.K28R045.datum010.translatedRoot
    Elkies28.K28R045.datum008.exponent Elkies28.K28R045.datum009.exponent Elkies28.K28R045.datum010.exponent
    Elkies28.K28R045.datum008.root Elkies28.K28R045.datum009.root Elkies28.K28R045.datum010.root
    9025 9026 9027
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum008 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum008 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum009 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum009 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum010 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum010 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9027, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135154) =
      [(9025, 2), (9026, 2), (9027, 2)])

/-- Fully split scalar CSR row 135155, above 93491. -/
theorem row_135155 : ordinaryPi (FullData.A.row (135155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93491) := ⟨Elkies28.K28R045.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135155 : Fin 149155) 93491
    Elkies28.K28R045.datum013.translatedRoot Elkies28.K28R045.datum014.translatedRoot Elkies28.K28R045.datum015.translatedRoot
    Elkies28.K28R045.datum013.exponent Elkies28.K28R045.datum014.exponent Elkies28.K28R045.datum015.exponent
    Elkies28.K28R045.datum013.root Elkies28.K28R045.datum014.root Elkies28.K28R045.datum015.root
    9030 9031 9032
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum013 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum013 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum014 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum014 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum015 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum015 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9032, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135155) =
      [(9030, 2), (9031, 2), (9032, 2)])

/-- Fully split scalar CSR row 135156, above 93493. -/
theorem row_135156 : ordinaryPi (FullData.A.row (135156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93493) := ⟨Elkies28.K28R045.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135156 : Fin 149155) 93493
    Elkies28.K28R045.datum016.translatedRoot Elkies28.K28R045.datum017.translatedRoot Elkies28.K28R045.datum018.translatedRoot
    Elkies28.K28R045.datum016.exponent Elkies28.K28R045.datum017.exponent Elkies28.K28R045.datum018.exponent
    Elkies28.K28R045.datum016.root Elkies28.K28R045.datum017.root Elkies28.K28R045.datum018.root
    9033 9034 9035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum016 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum016 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum017 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum017 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum018 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum018 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135156) =
      [(9033, 2), (9034, 2), (9035, 2)])

/-- Fully split scalar CSR row 135157, above 93529. -/
theorem row_135157 : ordinaryPi (FullData.A.row (135157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93529) := ⟨Elkies28.K28R045.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135157 : Fin 149155) 93529
    Elkies28.K28R045.datum022.translatedRoot Elkies28.K28R045.datum023.translatedRoot Elkies28.K28R045.datum024.translatedRoot
    Elkies28.K28R045.datum022.exponent Elkies28.K28R045.datum023.exponent Elkies28.K28R045.datum024.exponent
    Elkies28.K28R045.datum022.root Elkies28.K28R045.datum023.root Elkies28.K28R045.datum024.root
    9039 9040 9041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum022 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum022 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum023 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum023 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum024 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum024 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135157) =
      [(9039, 2), (9040, 2), (9041, 2)])

/-- Fully split scalar CSR row 135158, above 93607. -/
theorem row_135158 : ordinaryPi (FullData.A.row (135158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93607) := ⟨Elkies28.K28R045.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135158 : Fin 149155) 93607
    Elkies28.K28R045.datum030.translatedRoot Elkies28.K28R045.datum031.translatedRoot Elkies28.K28R045.datum032.translatedRoot
    Elkies28.K28R045.datum030.exponent Elkies28.K28R045.datum031.exponent Elkies28.K28R045.datum032.exponent
    Elkies28.K28R045.datum030.root Elkies28.K28R045.datum031.root Elkies28.K28R045.datum032.root
    9047 9048 9049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum030 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum030 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum031 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum031 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum032 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum032 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135158) =
      [(9047, 2), (9048, 2), (9049, 2)])

/-- Fully split scalar CSR row 135159, above 93637. -/
theorem row_135159 : ordinaryPi (FullData.A.row (135159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93637) := ⟨Elkies28.K28R045.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135159 : Fin 149155) 93637
    Elkies28.K28R045.datum034.translatedRoot Elkies28.K28R045.datum035.translatedRoot Elkies28.K28R045.datum036.translatedRoot
    Elkies28.K28R045.datum034.exponent Elkies28.K28R045.datum035.exponent Elkies28.K28R045.datum036.exponent
    Elkies28.K28R045.datum034.root Elkies28.K28R045.datum035.root Elkies28.K28R045.datum036.root
    9051 9052 9053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum034 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum034 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum035 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum035 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum036 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum036 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135159) =
      [(9051, 2), (9052, 2), (9053, 2)])

/-- Fully split scalar CSR row 135160, above 93701. -/
theorem row_135160 : ordinaryPi (FullData.A.row (135160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93701) := ⟨Elkies28.K28R045.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135160 : Fin 149155) 93701
    Elkies28.K28R045.datum037.translatedRoot Elkies28.K28R045.datum038.translatedRoot Elkies28.K28R045.datum039.translatedRoot
    Elkies28.K28R045.datum037.exponent Elkies28.K28R045.datum038.exponent Elkies28.K28R045.datum039.exponent
    Elkies28.K28R045.datum037.root Elkies28.K28R045.datum038.root Elkies28.K28R045.datum039.root
    9054 9055 9056
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum037 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum037 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum038 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum038 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum039 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum039 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9056, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135160) =
      [(9054, 2), (9055, 2), (9056, 2)])

/-- Fully split scalar CSR row 135161, above 93703. -/
theorem row_135161 : ordinaryPi (FullData.A.row (135161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93703) := ⟨Elkies28.K28R045.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135161 : Fin 149155) 93703
    Elkies28.K28R045.datum040.translatedRoot Elkies28.K28R045.datum041.translatedRoot Elkies28.K28R045.datum042.translatedRoot
    Elkies28.K28R045.datum040.exponent Elkies28.K28R045.datum041.exponent Elkies28.K28R045.datum042.exponent
    Elkies28.K28R045.datum040.root Elkies28.K28R045.datum041.root Elkies28.K28R045.datum042.root
    9057 9058 9059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum040 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum040 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum041 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum041 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum042 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum042 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135161) =
      [(9057, 2), (9058, 2), (9059, 2)])

/-- Fully split scalar CSR row 135162, above 93787. -/
theorem row_135162 : ordinaryPi (FullData.A.row (135162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93787) := ⟨Elkies28.K28R045.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135162 : Fin 149155) 93787
    Elkies28.K28R045.datum045.translatedRoot Elkies28.K28R045.datum046.translatedRoot Elkies28.K28R045.datum047.translatedRoot
    Elkies28.K28R045.datum045.exponent Elkies28.K28R045.datum046.exponent Elkies28.K28R045.datum047.exponent
    Elkies28.K28R045.datum045.root Elkies28.K28R045.datum046.root Elkies28.K28R045.datum047.root
    9062 9063 9064
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum045 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum045 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum046 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum046 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum047 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum047 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9064, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135162) =
      [(9062, 2), (9063, 2), (9064, 2)])

/-- Fully split scalar CSR row 135163, above 93811. -/
theorem row_135163 : ordinaryPi (FullData.A.row (135163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93811) := ⟨Elkies28.K28R045.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135163 : Fin 149155) 93811
    Elkies28.K28R045.datum049.translatedRoot Elkies28.K28R045.datum050.translatedRoot Elkies28.K28R045.datum051.translatedRoot
    Elkies28.K28R045.datum049.exponent Elkies28.K28R045.datum050.exponent Elkies28.K28R045.datum051.exponent
    Elkies28.K28R045.datum049.root Elkies28.K28R045.datum050.root Elkies28.K28R045.datum051.root
    9066 9067 9068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum049 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum049 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum050 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum050 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum051 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum051 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135163) =
      [(9066, 2), (9067, 2), (9068, 2)])

/-- Fully split scalar CSR row 135164, above 93967. -/
theorem row_135164 : ordinaryPi (FullData.A.row (135164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 93967) := ⟨Elkies28.K28R045.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135164 : Fin 149155) 93967
    Elkies28.K28R045.datum061.translatedRoot Elkies28.K28R045.datum062.translatedRoot Elkies28.K28R045.datum063.translatedRoot
    Elkies28.K28R045.datum061.exponent Elkies28.K28R045.datum062.exponent Elkies28.K28R045.datum063.exponent
    Elkies28.K28R045.datum061.root Elkies28.K28R045.datum062.root Elkies28.K28R045.datum063.root
    9078 9079 9080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum061 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum061 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum062 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum062 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum063 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum063 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135164) =
      [(9078, 2), (9079, 2), (9080, 2)])

/-- Fully split scalar CSR row 135165, above 94109. -/
theorem row_135165 : ordinaryPi (FullData.A.row (135165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94109) := ⟨Elkies28.K28R045.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135165 : Fin 149155) 94109
    Elkies28.K28R045.datum073.translatedRoot Elkies28.K28R045.datum074.translatedRoot Elkies28.K28R045.datum075.translatedRoot
    Elkies28.K28R045.datum073.exponent Elkies28.K28R045.datum074.exponent Elkies28.K28R045.datum075.exponent
    Elkies28.K28R045.datum073.root Elkies28.K28R045.datum074.root Elkies28.K28R045.datum075.root
    9090 9091 9092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum073 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum073 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum074 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum074 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum075 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum075 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135165) =
      [(9090, 2), (9091, 2), (9092, 2)])

/-- Fully split scalar CSR row 135166, above 94111. -/
theorem row_135166 : ordinaryPi (FullData.A.row (135166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94111) := ⟨Elkies28.K28R045.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135166 : Fin 149155) 94111
    Elkies28.K28R045.datum076.translatedRoot Elkies28.K28R045.datum077.translatedRoot Elkies28.K28R045.datum078.translatedRoot
    Elkies28.K28R045.datum076.exponent Elkies28.K28R045.datum077.exponent Elkies28.K28R045.datum078.exponent
    Elkies28.K28R045.datum076.root Elkies28.K28R045.datum077.root Elkies28.K28R045.datum078.root
    9093 9094 9095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum076 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum076 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum077 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum077 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum078 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum078 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135166) =
      [(9093, 2), (9094, 2), (9095, 2)])

/-- Fully split scalar CSR row 135167, above 94219. -/
theorem row_135167 : ordinaryPi (FullData.A.row (135167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94219) := ⟨Elkies28.K28R045.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135167 : Fin 149155) 94219
    Elkies28.K28R045.datum084.translatedRoot Elkies28.K28R045.datum085.translatedRoot Elkies28.K28R045.datum086.translatedRoot
    Elkies28.K28R045.datum084.exponent Elkies28.K28R045.datum085.exponent Elkies28.K28R045.datum086.exponent
    Elkies28.K28R045.datum084.root Elkies28.K28R045.datum085.root Elkies28.K28R045.datum086.root
    9101 9102 9103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum084 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum084 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum085 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum085 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum086 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum086 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135167) =
      [(9101, 2), (9102, 2), (9103, 2)])

/-- Fully split scalar CSR row 135168, above 94291. -/
theorem row_135168 : ordinaryPi (FullData.A.row (135168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94291) := ⟨Elkies28.K28R045.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135168 : Fin 149155) 94291
    Elkies28.K28R045.datum090.translatedRoot Elkies28.K28R045.datum091.translatedRoot Elkies28.K28R045.datum092.translatedRoot
    Elkies28.K28R045.datum090.exponent Elkies28.K28R045.datum091.exponent Elkies28.K28R045.datum092.exponent
    Elkies28.K28R045.datum090.root Elkies28.K28R045.datum091.root Elkies28.K28R045.datum092.root
    9107 9108 9109
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum090 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum090 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum091 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum091 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum092 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum092 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9109, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135168) =
      [(9107, 2), (9108, 2), (9109, 2)])

/-- Fully split scalar CSR row 135169, above 94307. -/
theorem row_135169 : ordinaryPi (FullData.A.row (135169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94307) := ⟨Elkies28.K28R045.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135169 : Fin 149155) 94307
    Elkies28.K28R045.datum093.translatedRoot Elkies28.K28R045.datum094.translatedRoot Elkies28.K28R045.datum095.translatedRoot
    Elkies28.K28R045.datum093.exponent Elkies28.K28R045.datum094.exponent Elkies28.K28R045.datum095.exponent
    Elkies28.K28R045.datum093.root Elkies28.K28R045.datum094.root Elkies28.K28R045.datum095.root
    9110 9111 9112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum093 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum093 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum094 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum094 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum095 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum095 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135169) =
      [(9110, 2), (9111, 2), (9112, 2)])

/-- Fully split scalar CSR row 135170, above 94331. -/
theorem row_135170 : ordinaryPi (FullData.A.row (135170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94331) := ⟨Elkies28.K28R045.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135170 : Fin 149155) 94331
    Elkies28.K28R045.datum098.translatedRoot Elkies28.K28R045.datum099.translatedRoot Elkies28.K28R045.datum100.translatedRoot
    Elkies28.K28R045.datum098.exponent Elkies28.K28R045.datum099.exponent Elkies28.K28R045.datum100.exponent
    Elkies28.K28R045.datum098.root Elkies28.K28R045.datum099.root Elkies28.K28R045.datum100.root
    9115 9116 9117
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum098 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum098 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum099 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum099 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum100 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum100 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9117, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135170) =
      [(9115, 2), (9116, 2), (9117, 2)])

/-- Fully split scalar CSR row 135171, above 94379. -/
theorem row_135171 : ordinaryPi (FullData.A.row (135171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94379) := ⟨Elkies28.K28R045.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135171 : Fin 149155) 94379
    Elkies28.K28R045.datum104.translatedRoot Elkies28.K28R045.datum105.translatedRoot Elkies28.K28R045.datum106.translatedRoot
    Elkies28.K28R045.datum104.exponent Elkies28.K28R045.datum105.exponent Elkies28.K28R045.datum106.exponent
    Elkies28.K28R045.datum104.root Elkies28.K28R045.datum105.root Elkies28.K28R045.datum106.root
    9121 9122 9123
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum104 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum104 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum105 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum105 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum106 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum106 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9123, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135171) =
      [(9121, 2), (9122, 2), (9123, 2)])

/-- Fully split scalar CSR row 135172, above 94397. -/
theorem row_135172 : ordinaryPi (FullData.A.row (135172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94397) := ⟨Elkies28.K28R045.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135172 : Fin 149155) 94397
    Elkies28.K28R045.datum107.translatedRoot Elkies28.K28R045.datum108.translatedRoot Elkies28.K28R045.datum109.translatedRoot
    Elkies28.K28R045.datum107.exponent Elkies28.K28R045.datum108.exponent Elkies28.K28R045.datum109.exponent
    Elkies28.K28R045.datum107.root Elkies28.K28R045.datum108.root Elkies28.K28R045.datum109.root
    9124 9125 9126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum107 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum107 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum108 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum108 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum109 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum109 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135172) =
      [(9124, 2), (9125, 2), (9126, 2)])

/-- Fully split scalar CSR row 135173, above 94441. -/
theorem row_135173 : ordinaryPi (FullData.A.row (135173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94441) := ⟨Elkies28.K28R045.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135173 : Fin 149155) 94441
    Elkies28.K28R045.datum114.translatedRoot Elkies28.K28R045.datum115.translatedRoot Elkies28.K28R045.datum116.translatedRoot
    Elkies28.K28R045.datum114.exponent Elkies28.K28R045.datum115.exponent Elkies28.K28R045.datum116.exponent
    Elkies28.K28R045.datum114.root Elkies28.K28R045.datum115.root Elkies28.K28R045.datum116.root
    9131 9132 9133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum114 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum114 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum115 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum115 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum116 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum116 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135173) =
      [(9131, 2), (9132, 2), (9133, 2)])

/-- Fully split scalar CSR row 135174, above 94513. -/
theorem row_135174 : ordinaryPi (FullData.A.row (135174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94513) := ⟨Elkies28.K28R045.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135174 : Fin 149155) 94513
    Elkies28.K28R045.datum120.translatedRoot Elkies28.K28R045.datum121.translatedRoot Elkies28.K28R045.datum122.translatedRoot
    Elkies28.K28R045.datum120.exponent Elkies28.K28R045.datum121.exponent Elkies28.K28R045.datum122.exponent
    Elkies28.K28R045.datum120.root Elkies28.K28R045.datum121.root Elkies28.K28R045.datum122.root
    9137 9138 9139
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum120 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum120 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum121 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum121 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum122 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum122 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9139, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135174) =
      [(9137, 2), (9138, 2), (9139, 2)])

/-- Fully split scalar CSR row 135175, above 94529. -/
theorem row_135175 : ordinaryPi (FullData.A.row (135175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94529) := ⟨Elkies28.K28R045.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135175 : Fin 149155) 94529
    Elkies28.K28R045.datum123.translatedRoot Elkies28.K28R045.datum124.translatedRoot Elkies28.K28R045.datum125.translatedRoot
    Elkies28.K28R045.datum123.exponent Elkies28.K28R045.datum124.exponent Elkies28.K28R045.datum125.exponent
    Elkies28.K28R045.datum123.root Elkies28.K28R045.datum124.root Elkies28.K28R045.datum125.root
    9140 9141 9142
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum123 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum123 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum124 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum124 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum125 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum125 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9142, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135175) =
      [(9140, 2), (9141, 2), (9142, 2)])

/-- Fully split scalar CSR row 135176, above 94531. -/
theorem row_135176 : ordinaryPi (FullData.A.row (135176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94531) := ⟨Elkies28.K28R045.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135176 : Fin 149155) 94531
    Elkies28.K28R045.datum126.translatedRoot Elkies28.K28R045.datum127.translatedRoot Elkies28.K28R045.datum128.translatedRoot
    Elkies28.K28R045.datum126.exponent Elkies28.K28R045.datum127.exponent Elkies28.K28R045.datum128.exponent
    Elkies28.K28R045.datum126.root Elkies28.K28R045.datum127.root Elkies28.K28R045.datum128.root
    9143 9144 9145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum126 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum126 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum127 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum127 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum128 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum128 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135176) =
      [(9143, 2), (9144, 2), (9145, 2)])

/-- Fully split scalar CSR row 135177, above 94559. -/
theorem row_135177 : ordinaryPi (FullData.A.row (135177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94559) := ⟨Elkies28.K28R045.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135177 : Fin 149155) 94559
    Elkies28.K28R045.datum131.translatedRoot Elkies28.K28R045.datum132.translatedRoot Elkies28.K28R045.datum133.translatedRoot
    Elkies28.K28R045.datum131.exponent Elkies28.K28R045.datum132.exponent Elkies28.K28R045.datum133.exponent
    Elkies28.K28R045.datum131.root Elkies28.K28R045.datum132.root Elkies28.K28R045.datum133.root
    9148 9149 9150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum131 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum131 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum132 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum132 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum133 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum133 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135177) =
      [(9148, 2), (9149, 2), (9150, 2)])

/-- Fully split scalar CSR row 135178, above 94597. -/
theorem row_135178 : ordinaryPi (FullData.A.row (135178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94597) := ⟨Elkies28.K28R045.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135178 : Fin 149155) 94597
    Elkies28.K28R045.datum135.translatedRoot Elkies28.K28R045.datum136.translatedRoot Elkies28.K28R045.datum137.translatedRoot
    Elkies28.K28R045.datum135.exponent Elkies28.K28R045.datum136.exponent Elkies28.K28R045.datum137.exponent
    Elkies28.K28R045.datum135.root Elkies28.K28R045.datum136.root Elkies28.K28R045.datum137.root
    9152 9153 9154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum135 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum135 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum136 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum136 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum137 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum137 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135178) =
      [(9152, 2), (9153, 2), (9154, 2)])

/-- Fully split scalar CSR row 135179, above 94811. -/
theorem row_135179 : ordinaryPi (FullData.A.row (135179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94811) := ⟨Elkies28.K28R045.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135179 : Fin 149155) 94811
    Elkies28.K28R045.datum147.translatedRoot Elkies28.K28R045.datum148.translatedRoot Elkies28.K28R045.datum149.translatedRoot
    Elkies28.K28R045.datum147.exponent Elkies28.K28R045.datum148.exponent Elkies28.K28R045.datum149.exponent
    Elkies28.K28R045.datum147.root Elkies28.K28R045.datum148.root Elkies28.K28R045.datum149.root
    9164 9165 9166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum147 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum147 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum148 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum148 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum149 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum149 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135179) =
      [(9164, 2), (9165, 2), (9166, 2)])

/-- Fully split scalar CSR row 135180, above 94837. -/
theorem row_135180 : ordinaryPi (FullData.A.row (135180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94837) := ⟨Elkies28.K28R045.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135180 : Fin 149155) 94837
    Elkies28.K28R045.datum152.translatedRoot Elkies28.K28R045.datum153.translatedRoot Elkies28.K28R045.datum154.translatedRoot
    Elkies28.K28R045.datum152.exponent Elkies28.K28R045.datum153.exponent Elkies28.K28R045.datum154.exponent
    Elkies28.K28R045.datum152.root Elkies28.K28R045.datum153.root Elkies28.K28R045.datum154.root
    9169 9170 9171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum152 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum152 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum153 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum153 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum154 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum154 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135180) =
      [(9169, 2), (9170, 2), (9171, 2)])

/-- Fully split scalar CSR row 135181, above 94841. -/
theorem row_135181 : ordinaryPi (FullData.A.row (135181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94841) := ⟨Elkies28.K28R045.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135181 : Fin 149155) 94841
    Elkies28.K28R045.datum155.translatedRoot Elkies28.K28R045.datum156.translatedRoot Elkies28.K28R045.datum157.translatedRoot
    Elkies28.K28R045.datum155.exponent Elkies28.K28R045.datum156.exponent Elkies28.K28R045.datum157.exponent
    Elkies28.K28R045.datum155.root Elkies28.K28R045.datum156.root Elkies28.K28R045.datum157.root
    9172 9173 9174
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum155 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum155 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum156 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum156 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum157 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum157 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9174, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135181) =
      [(9172, 2), (9173, 2), (9174, 2)])

/-- Fully split scalar CSR row 135182, above 94847. -/
theorem row_135182 : ordinaryPi (FullData.A.row (135182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94847) := ⟨Elkies28.K28R045.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135182 : Fin 149155) 94847
    Elkies28.K28R045.datum158.translatedRoot Elkies28.K28R045.datum159.translatedRoot Elkies28.K28R045.datum160.translatedRoot
    Elkies28.K28R045.datum158.exponent Elkies28.K28R045.datum159.exponent Elkies28.K28R045.datum160.exponent
    Elkies28.K28R045.datum158.root Elkies28.K28R045.datum159.root Elkies28.K28R045.datum160.root
    9175 9176 9177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum158 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum158 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum159 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum159 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum160 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum160 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135182) =
      [(9175, 2), (9176, 2), (9177, 2)])

/-- Fully split scalar CSR row 135183, above 94999. -/
theorem row_135183 : ordinaryPi (FullData.A.row (135183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 94999) := ⟨Elkies28.K28R045.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135183 : Fin 149155) 94999
    Elkies28.K28R045.datum166.translatedRoot Elkies28.K28R045.datum167.translatedRoot Elkies28.K28R045.datum168.translatedRoot
    Elkies28.K28R045.datum166.exponent Elkies28.K28R045.datum167.exponent Elkies28.K28R045.datum168.exponent
    Elkies28.K28R045.datum166.root Elkies28.K28R045.datum167.root Elkies28.K28R045.datum168.root
    9183 9184 9185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum166 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum166 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum167 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum167 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum168 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum168 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135183) =
      [(9183, 2), (9184, 2), (9185, 2)])

/-- Fully split scalar CSR row 135184, above 95009. -/
theorem row_135184 : ordinaryPi (FullData.A.row (135184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95009) := ⟨Elkies28.K28R045.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135184 : Fin 149155) 95009
    Elkies28.K28R045.datum170.translatedRoot Elkies28.K28R045.datum171.translatedRoot Elkies28.K28R045.datum172.translatedRoot
    Elkies28.K28R045.datum170.exponent Elkies28.K28R045.datum171.exponent Elkies28.K28R045.datum172.exponent
    Elkies28.K28R045.datum170.root Elkies28.K28R045.datum171.root Elkies28.K28R045.datum172.root
    9187 9188 9189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum170 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum170 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum171 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum171 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum172 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum172 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135184) =
      [(9187, 2), (9188, 2), (9189, 2)])

/-- Fully split scalar CSR row 135185, above 95063. -/
theorem row_135185 : ordinaryPi (FullData.A.row (135185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95063) := ⟨Elkies28.K28R045.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135185 : Fin 149155) 95063
    Elkies28.K28R045.datum175.translatedRoot Elkies28.K28R045.datum176.translatedRoot Elkies28.K28R045.datum177.translatedRoot
    Elkies28.K28R045.datum175.exponent Elkies28.K28R045.datum176.exponent Elkies28.K28R045.datum177.exponent
    Elkies28.K28R045.datum175.root Elkies28.K28R045.datum176.root Elkies28.K28R045.datum177.root
    9192 9193 9194
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum175 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum175 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum176 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum176 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum177 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum177 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9194, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135185) =
      [(9192, 2), (9193, 2), (9194, 2)])

/-- Fully split scalar CSR row 135186, above 95107. -/
theorem row_135186 : ordinaryPi (FullData.A.row (135186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95107) := ⟨Elkies28.K28R045.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135186 : Fin 149155) 95107
    Elkies28.K28R045.datum180.translatedRoot Elkies28.K28R045.datum181.translatedRoot Elkies28.K28R045.datum182.translatedRoot
    Elkies28.K28R045.datum180.exponent Elkies28.K28R045.datum181.exponent Elkies28.K28R045.datum182.exponent
    Elkies28.K28R045.datum180.root Elkies28.K28R045.datum181.root Elkies28.K28R045.datum182.root
    9197 9198 9199
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum180 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum180 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum181 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum181 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum182 ∈ Elkies28.K28C045.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum182 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9199, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135186) =
      [(9197, 2), (9198, 2), (9199, 2)])

/-- Fully split scalar CSR row 135187, above 95273. -/
theorem row_135187 : ordinaryPi (FullData.A.row (135187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95273) := ⟨Elkies28.K28R045.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135187 : Fin 149155) 95273
    Elkies28.K28R045.datum191.translatedRoot Elkies28.K28R045.datum192.translatedRoot Elkies28.K28R045.datum193.translatedRoot
    Elkies28.K28R045.datum191.exponent Elkies28.K28R045.datum192.exponent Elkies28.K28R045.datum193.exponent
    Elkies28.K28R045.datum191.root Elkies28.K28R045.datum192.root Elkies28.K28R045.datum193.root
    9208 9209 9210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum191 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum191 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum192 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum192 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum193 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum193 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135187) =
      [(9208, 2), (9209, 2), (9210, 2)])

/-- Fully split scalar CSR row 135188, above 95287. -/
theorem row_135188 : ordinaryPi (FullData.A.row (135188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95287) := ⟨Elkies28.K28R045.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135188 : Fin 149155) 95287
    Elkies28.K28R045.datum195.translatedRoot Elkies28.K28R045.datum196.translatedRoot Elkies28.K28R045.datum197.translatedRoot
    Elkies28.K28R045.datum195.exponent Elkies28.K28R045.datum196.exponent Elkies28.K28R045.datum197.exponent
    Elkies28.K28R045.datum195.root Elkies28.K28R045.datum196.root Elkies28.K28R045.datum197.root
    9212 9213 9214
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum195 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum195 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum196 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum196 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum197 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum197 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9214, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135188) =
      [(9212, 2), (9213, 2), (9214, 2)])

/-- Fully split scalar CSR row 135189, above 95317. -/
theorem row_135189 : ordinaryPi (FullData.A.row (135189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95317) := ⟨Elkies28.K28R045.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135189 : Fin 149155) 95317
    Elkies28.K28R045.datum199.translatedRoot Elkies28.K28R046.datum000.translatedRoot Elkies28.K28R046.datum001.translatedRoot
    Elkies28.K28R045.datum199.exponent Elkies28.K28R046.datum000.exponent Elkies28.K28R046.datum001.exponent
    Elkies28.K28R045.datum199.root Elkies28.K28R046.datum000.root Elkies28.K28R046.datum001.root
    9216 9217 9218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum199 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum199 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum000 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum000 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum001 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum001 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135189) =
      [(9216, 2), (9217, 2), (9218, 2)])

/-- Fully split scalar CSR row 135190, above 95339. -/
theorem row_135190 : ordinaryPi (FullData.A.row (135190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95339) := ⟨Elkies28.K28R046.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135190 : Fin 149155) 95339
    Elkies28.K28R046.datum002.translatedRoot Elkies28.K28R046.datum003.translatedRoot Elkies28.K28R046.datum004.translatedRoot
    Elkies28.K28R046.datum002.exponent Elkies28.K28R046.datum003.exponent Elkies28.K28R046.datum004.exponent
    Elkies28.K28R046.datum002.root Elkies28.K28R046.datum003.root Elkies28.K28R046.datum004.root
    9219 9220 9221
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum002 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum002 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum003 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum003 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum004 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum004 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9221, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135190) =
      [(9219, 2), (9220, 2), (9221, 2)])

/-- Fully split scalar CSR row 135191, above 95419. -/
theorem row_135191 : ordinaryPi (FullData.A.row (135191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95419) := ⟨Elkies28.K28R046.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135191 : Fin 149155) 95419
    Elkies28.K28R046.datum007.translatedRoot Elkies28.K28R046.datum008.translatedRoot Elkies28.K28R046.datum009.translatedRoot
    Elkies28.K28R046.datum007.exponent Elkies28.K28R046.datum008.exponent Elkies28.K28R046.datum009.exponent
    Elkies28.K28R046.datum007.root Elkies28.K28R046.datum008.root Elkies28.K28R046.datum009.root
    9224 9225 9226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum007 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum007 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum008 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum008 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum009 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum009 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135191) =
      [(9224, 2), (9225, 2), (9226, 2)])

/-- Fully split scalar CSR row 135192, above 95783. -/
theorem row_135192 : ordinaryPi (FullData.A.row (135192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95783) := ⟨Elkies28.K28R046.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135192 : Fin 149155) 95783
    Elkies28.K28R046.datum032.translatedRoot Elkies28.K28R046.datum033.translatedRoot Elkies28.K28R046.datum034.translatedRoot
    Elkies28.K28R046.datum032.exponent Elkies28.K28R046.datum033.exponent Elkies28.K28R046.datum034.exponent
    Elkies28.K28R046.datum032.root Elkies28.K28R046.datum033.root Elkies28.K28R046.datum034.root
    9249 9250 9251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum032 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum032 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum033 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum033 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum034 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum034 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135192) =
      [(9249, 2), (9250, 2), (9251, 2)])

/-- Fully split scalar CSR row 135193, above 95801. -/
theorem row_135193 : ordinaryPi (FullData.A.row (135193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95801) := ⟨Elkies28.K28R046.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135193 : Fin 149155) 95801
    Elkies28.K28R046.datum035.translatedRoot Elkies28.K28R046.datum036.translatedRoot Elkies28.K28R046.datum037.translatedRoot
    Elkies28.K28R046.datum035.exponent Elkies28.K28R046.datum036.exponent Elkies28.K28R046.datum037.exponent
    Elkies28.K28R046.datum035.root Elkies28.K28R046.datum036.root Elkies28.K28R046.datum037.root
    9252 9253 9254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum035 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum035 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum036 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum036 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum037 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum037 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135193) =
      [(9252, 2), (9253, 2), (9254, 2)])

/-- Fully split scalar CSR row 135194, above 95873. -/
theorem row_135194 : ordinaryPi (FullData.A.row (135194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95873) := ⟨Elkies28.K28R046.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135194 : Fin 149155) 95873
    Elkies28.K28R046.datum041.translatedRoot Elkies28.K28R046.datum042.translatedRoot Elkies28.K28R046.datum043.translatedRoot
    Elkies28.K28R046.datum041.exponent Elkies28.K28R046.datum042.exponent Elkies28.K28R046.datum043.exponent
    Elkies28.K28R046.datum041.root Elkies28.K28R046.datum042.root Elkies28.K28R046.datum043.root
    9258 9259 9260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum041 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum041 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum042 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum042 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum043 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum043 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135194) =
      [(9258, 2), (9259, 2), (9260, 2)])

/-- Fully split scalar CSR row 135195, above 95881. -/
theorem row_135195 : ordinaryPi (FullData.A.row (135195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95881) := ⟨Elkies28.K28R046.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135195 : Fin 149155) 95881
    Elkies28.K28R046.datum044.translatedRoot Elkies28.K28R046.datum045.translatedRoot Elkies28.K28R046.datum046.translatedRoot
    Elkies28.K28R046.datum044.exponent Elkies28.K28R046.datum045.exponent Elkies28.K28R046.datum046.exponent
    Elkies28.K28R046.datum044.root Elkies28.K28R046.datum045.root Elkies28.K28R046.datum046.root
    9261 9262 9263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum044 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum044 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum045 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum045 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum046 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum046 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135195) =
      [(9261, 2), (9262, 2), (9263, 2)])

/-- Fully split scalar CSR row 135196, above 95929. -/
theorem row_135196 : ordinaryPi (FullData.A.row (135196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95929) := ⟨Elkies28.K28R046.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135196 : Fin 149155) 95929
    Elkies28.K28R046.datum049.translatedRoot Elkies28.K28R046.datum050.translatedRoot Elkies28.K28R046.datum051.translatedRoot
    Elkies28.K28R046.datum049.exponent Elkies28.K28R046.datum050.exponent Elkies28.K28R046.datum051.exponent
    Elkies28.K28R046.datum049.root Elkies28.K28R046.datum050.root Elkies28.K28R046.datum051.root
    9266 9267 9268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum049 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum049 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum050 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum050 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum051 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum051 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135196) =
      [(9266, 2), (9267, 2), (9268, 2)])

/-- Fully split scalar CSR row 135197, above 95989. -/
theorem row_135197 : ordinaryPi (FullData.A.row (135197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 95989) := ⟨Elkies28.K28R046.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135197 : Fin 149155) 95989
    Elkies28.K28R046.datum054.translatedRoot Elkies28.K28R046.datum055.translatedRoot Elkies28.K28R046.datum056.translatedRoot
    Elkies28.K28R046.datum054.exponent Elkies28.K28R046.datum055.exponent Elkies28.K28R046.datum056.exponent
    Elkies28.K28R046.datum054.root Elkies28.K28R046.datum055.root Elkies28.K28R046.datum056.root
    9271 9272 9273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum054 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum054 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum055 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum055 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum056 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum056 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135197) =
      [(9271, 2), (9272, 2), (9273, 2)])

/-- Fully split scalar CSR row 135198, above 96461. -/
theorem row_135198 : ordinaryPi (FullData.A.row (135198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 96461) := ⟨Elkies28.K28R046.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135198 : Fin 149155) 96461
    Elkies28.K28R046.datum079.translatedRoot Elkies28.K28R046.datum080.translatedRoot Elkies28.K28R046.datum081.translatedRoot
    Elkies28.K28R046.datum079.exponent Elkies28.K28R046.datum080.exponent Elkies28.K28R046.datum081.exponent
    Elkies28.K28R046.datum079.root Elkies28.K28R046.datum080.root Elkies28.K28R046.datum081.root
    9296 9297 9298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum079 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum079 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum080 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum080 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum081 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum081 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135198) =
      [(9296, 2), (9297, 2), (9298, 2)])

/-- Fully split scalar CSR row 135199, above 96799. -/
theorem row_135199 : ordinaryPi (FullData.A.row (135199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 96799) := ⟨Elkies28.K28R046.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135199 : Fin 149155) 96799
    Elkies28.K28R046.datum103.translatedRoot Elkies28.K28R046.datum104.translatedRoot Elkies28.K28R046.datum105.translatedRoot
    Elkies28.K28R046.datum103.exponent Elkies28.K28R046.datum104.exponent Elkies28.K28R046.datum105.exponent
    Elkies28.K28R046.datum103.root Elkies28.K28R046.datum104.root Elkies28.K28R046.datum105.root
    9320 9321 9322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum103 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum103 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum104 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum104 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum105 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum105 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135199) =
      [(9320, 2), (9321, 2), (9322, 2)])

/-- Fully split scalar CSR row 135200, above 96827. -/
theorem row_135200 : ordinaryPi (FullData.A.row (135200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 96827) := ⟨Elkies28.K28R046.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135200 : Fin 149155) 96827
    Elkies28.K28R046.datum108.translatedRoot Elkies28.K28R046.datum109.translatedRoot Elkies28.K28R046.datum110.translatedRoot
    Elkies28.K28R046.datum108.exponent Elkies28.K28R046.datum109.exponent Elkies28.K28R046.datum110.exponent
    Elkies28.K28R046.datum108.root Elkies28.K28R046.datum109.root Elkies28.K28R046.datum110.root
    9325 9326 9327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum108 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum108 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum109 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum109 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum110 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum110 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135200) =
      [(9325, 2), (9326, 2), (9327, 2)])

/-- Fully split scalar CSR row 135201, above 96857. -/
theorem row_135201 : ordinaryPi (FullData.A.row (135201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 96857) := ⟨Elkies28.K28R046.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135201 : Fin 149155) 96857
    Elkies28.K28R046.datum112.translatedRoot Elkies28.K28R046.datum113.translatedRoot Elkies28.K28R046.datum114.translatedRoot
    Elkies28.K28R046.datum112.exponent Elkies28.K28R046.datum113.exponent Elkies28.K28R046.datum114.exponent
    Elkies28.K28R046.datum112.root Elkies28.K28R046.datum113.root Elkies28.K28R046.datum114.root
    9329 9330 9331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum112 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum112 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum113 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum113 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum114 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum114 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135201) =
      [(9329, 2), (9330, 2), (9331, 2)])

/-- Fully split scalar CSR row 135202, above 97001. -/
theorem row_135202 : ordinaryPi (FullData.A.row (135202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 97001) := ⟨Elkies28.K28R046.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135202 : Fin 149155) 97001
    Elkies28.K28R046.datum120.translatedRoot Elkies28.K28R046.datum121.translatedRoot Elkies28.K28R046.datum122.translatedRoot
    Elkies28.K28R046.datum120.exponent Elkies28.K28R046.datum121.exponent Elkies28.K28R046.datum122.exponent
    Elkies28.K28R046.datum120.root Elkies28.K28R046.datum121.root Elkies28.K28R046.datum122.root
    9337 9338 9339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum120 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum120 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum121 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum121 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum122 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum122 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135202) =
      [(9337, 2), (9338, 2), (9339, 2)])

/-- Fully split scalar CSR row 135203, above 97171. -/
theorem row_135203 : ordinaryPi (FullData.A.row (135203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 97171) := ⟨Elkies28.K28R046.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135203 : Fin 149155) 97171
    Elkies28.K28R046.datum130.translatedRoot Elkies28.K28R046.datum131.translatedRoot Elkies28.K28R046.datum132.translatedRoot
    Elkies28.K28R046.datum130.exponent Elkies28.K28R046.datum131.exponent Elkies28.K28R046.datum132.exponent
    Elkies28.K28R046.datum130.root Elkies28.K28R046.datum131.root Elkies28.K28R046.datum132.root
    9347 9348 9349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum130 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum130 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum131 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum131 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum132 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum132 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135203) =
      [(9347, 2), (9348, 2), (9349, 2)])

/-- Fully split scalar CSR row 135204, above 97177. -/
theorem row_135204 : ordinaryPi (FullData.A.row (135204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 97177) := ⟨Elkies28.K28R046.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135204 : Fin 149155) 97177
    Elkies28.K28R046.datum133.translatedRoot Elkies28.K28R046.datum134.translatedRoot Elkies28.K28R046.datum135.translatedRoot
    Elkies28.K28R046.datum133.exponent Elkies28.K28R046.datum134.exponent Elkies28.K28R046.datum135.exponent
    Elkies28.K28R046.datum133.root Elkies28.K28R046.datum134.root Elkies28.K28R046.datum135.root
    9350 9351 9352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum133 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum133 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum134 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum134 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum135 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum135 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135204) =
      [(9350, 2), (9351, 2), (9352, 2)])

/-- Fully split scalar CSR row 135205, above 97453. -/
theorem row_135205 : ordinaryPi (FullData.A.row (135205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 97453) := ⟨Elkies28.K28R046.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135205 : Fin 149155) 97453
    Elkies28.K28R046.datum144.translatedRoot Elkies28.K28R046.datum145.translatedRoot Elkies28.K28R046.datum146.translatedRoot
    Elkies28.K28R046.datum144.exponent Elkies28.K28R046.datum145.exponent Elkies28.K28R046.datum146.exponent
    Elkies28.K28R046.datum144.root Elkies28.K28R046.datum145.root Elkies28.K28R046.datum146.root
    9361 9362 9363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum144 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum144 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum145 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum145 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum146 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum146 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135205) =
      [(9361, 2), (9362, 2), (9363, 2)])

/-- Fully split scalar CSR row 135206, above 97579. -/
theorem row_135206 : ordinaryPi (FullData.A.row (135206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 97579) := ⟨Elkies28.K28R046.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135206 : Fin 149155) 97579
    Elkies28.K28R046.datum153.translatedRoot Elkies28.K28R046.datum154.translatedRoot Elkies28.K28R046.datum155.translatedRoot
    Elkies28.K28R046.datum153.exponent Elkies28.K28R046.datum154.exponent Elkies28.K28R046.datum155.exponent
    Elkies28.K28R046.datum153.root Elkies28.K28R046.datum154.root Elkies28.K28R046.datum155.root
    9370 9371 9372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum153 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum153 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum154 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum154 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum155 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum155 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135206) =
      [(9370, 2), (9371, 2), (9372, 2)])

/-- Fully split scalar CSR row 135207, above 97729. -/
theorem row_135207 : ordinaryPi (FullData.A.row (135207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 97729) := ⟨Elkies28.K28R046.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135207 : Fin 149155) 97729
    Elkies28.K28R046.datum162.translatedRoot Elkies28.K28R046.datum163.translatedRoot Elkies28.K28R046.datum164.translatedRoot
    Elkies28.K28R046.datum162.exponent Elkies28.K28R046.datum163.exponent Elkies28.K28R046.datum164.exponent
    Elkies28.K28R046.datum162.root Elkies28.K28R046.datum163.root Elkies28.K28R046.datum164.root
    9379 9380 9381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum162 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum162 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum163 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum163 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum164 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum164 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135207) =
      [(9379, 2), (9380, 2), (9381, 2)])

/-- Fully split scalar CSR row 135208, above 97789. -/
theorem row_135208 : ordinaryPi (FullData.A.row (135208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 97789) := ⟨Elkies28.K28R046.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135208 : Fin 149155) 97789
    Elkies28.K28R046.datum168.translatedRoot Elkies28.K28R046.datum169.translatedRoot Elkies28.K28R046.datum170.translatedRoot
    Elkies28.K28R046.datum168.exponent Elkies28.K28R046.datum169.exponent Elkies28.K28R046.datum170.exponent
    Elkies28.K28R046.datum168.root Elkies28.K28R046.datum169.root Elkies28.K28R046.datum170.root
    9385 9386 9387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum168 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum168 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum169 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum169 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum170 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum170 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135208) =
      [(9385, 2), (9386, 2), (9387, 2)])

/-- Fully split scalar CSR row 135209, above 97813. -/
theorem row_135209 : ordinaryPi (FullData.A.row (135209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 97813) := ⟨Elkies28.K28R046.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135209 : Fin 149155) 97813
    Elkies28.K28R046.datum171.translatedRoot Elkies28.K28R046.datum172.translatedRoot Elkies28.K28R046.datum173.translatedRoot
    Elkies28.K28R046.datum171.exponent Elkies28.K28R046.datum172.exponent Elkies28.K28R046.datum173.exponent
    Elkies28.K28R046.datum171.root Elkies28.K28R046.datum172.root Elkies28.K28R046.datum173.root
    9388 9389 9390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum171 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum171 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum172 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum172 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum173 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum173 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135209) =
      [(9388, 2), (9389, 2), (9390, 2)])

/-- Fully split scalar CSR row 135210, above 97829. -/
theorem row_135210 : ordinaryPi (FullData.A.row (135210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 97829) := ⟨Elkies28.K28R046.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135210 : Fin 149155) 97829
    Elkies28.K28R046.datum174.translatedRoot Elkies28.K28R046.datum175.translatedRoot Elkies28.K28R046.datum176.translatedRoot
    Elkies28.K28R046.datum174.exponent Elkies28.K28R046.datum175.exponent Elkies28.K28R046.datum176.exponent
    Elkies28.K28R046.datum174.root Elkies28.K28R046.datum175.root Elkies28.K28R046.datum176.root
    9391 9392 9393
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum174 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum174 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum175 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum175 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum176 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum176 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9393, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135210) =
      [(9391, 2), (9392, 2), (9393, 2)])

/-- Fully split scalar CSR row 135211, above 97843. -/
theorem row_135211 : ordinaryPi (FullData.A.row (135211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 97843) := ⟨Elkies28.K28R046.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135211 : Fin 149155) 97843
    Elkies28.K28R046.datum178.translatedRoot Elkies28.K28R046.datum179.translatedRoot Elkies28.K28R046.datum180.translatedRoot
    Elkies28.K28R046.datum178.exponent Elkies28.K28R046.datum179.exponent Elkies28.K28R046.datum180.exponent
    Elkies28.K28R046.datum178.root Elkies28.K28R046.datum179.root Elkies28.K28R046.datum180.root
    9395 9396 9397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum178 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum178 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum179 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum179 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum180 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum180 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135211) =
      [(9395, 2), (9396, 2), (9397, 2)])

/-- Fully split scalar CSR row 135212, above 97861. -/
theorem row_135212 : ordinaryPi (FullData.A.row (135212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 97861) := ⟨Elkies28.K28R046.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135212 : Fin 149155) 97861
    Elkies28.K28R046.datum182.translatedRoot Elkies28.K28R046.datum183.translatedRoot Elkies28.K28R046.datum184.translatedRoot
    Elkies28.K28R046.datum182.exponent Elkies28.K28R046.datum183.exponent Elkies28.K28R046.datum184.exponent
    Elkies28.K28R046.datum182.root Elkies28.K28R046.datum183.root Elkies28.K28R046.datum184.root
    9399 9400 9401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum182 ∈ Elkies28.K28C046.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum182 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum183 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum183 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum184 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum184 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135212) =
      [(9399, 2), (9400, 2), (9401, 2)])

/-- Fully split scalar CSR row 135213, above 97967. -/
theorem row_135213 : ordinaryPi (FullData.A.row (135213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 97967) := ⟨Elkies28.K28R046.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135213 : Fin 149155) 97967
    Elkies28.K28R046.datum191.translatedRoot Elkies28.K28R046.datum192.translatedRoot Elkies28.K28R046.datum193.translatedRoot
    Elkies28.K28R046.datum191.exponent Elkies28.K28R046.datum192.exponent Elkies28.K28R046.datum193.exponent
    Elkies28.K28R046.datum191.root Elkies28.K28R046.datum192.root Elkies28.K28R046.datum193.root
    9408 9409 9410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum191 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum191 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum192 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum192 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum193 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum193 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135213) =
      [(9408, 2), (9409, 2), (9410, 2)])

/-- Fully split scalar CSR row 135214, above 98143. -/
theorem row_135214 : ordinaryPi (FullData.A.row (135214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98143) := ⟨Elkies28.K28R046.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135214 : Fin 149155) 98143
    Elkies28.K28R046.datum199.translatedRoot Elkies28.K28R047.datum000.translatedRoot Elkies28.K28R047.datum001.translatedRoot
    Elkies28.K28R046.datum199.exponent Elkies28.K28R047.datum000.exponent Elkies28.K28R047.datum001.exponent
    Elkies28.K28R046.datum199.root Elkies28.K28R047.datum000.root Elkies28.K28R047.datum001.root
    9416 9417 9418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum199 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum199 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R046.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum000 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum000 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum001 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum001 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135214) =
      [(9416, 2), (9417, 2), (9418, 2)])

/-- Fully split scalar CSR row 135215, above 98257. -/
theorem row_135215 : ordinaryPi (FullData.A.row (135215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98257) := ⟨Elkies28.K28R047.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135215 : Fin 149155) 98257
    Elkies28.K28R047.datum005.translatedRoot Elkies28.K28R047.datum006.translatedRoot Elkies28.K28R047.datum007.translatedRoot
    Elkies28.K28R047.datum005.exponent Elkies28.K28R047.datum006.exponent Elkies28.K28R047.datum007.exponent
    Elkies28.K28R047.datum005.root Elkies28.K28R047.datum006.root Elkies28.K28R047.datum007.root
    9422 9423 9424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum005 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum005 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum006 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum006 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum007 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum007 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135215) =
      [(9422, 2), (9423, 2), (9424, 2)])

/-- Fully split scalar CSR row 135216, above 98321. -/
theorem row_135216 : ordinaryPi (FullData.A.row (135216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98321) := ⟨Elkies28.K28R047.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135216 : Fin 149155) 98321
    Elkies28.K28R047.datum011.translatedRoot Elkies28.K28R047.datum012.translatedRoot Elkies28.K28R047.datum013.translatedRoot
    Elkies28.K28R047.datum011.exponent Elkies28.K28R047.datum012.exponent Elkies28.K28R047.datum013.exponent
    Elkies28.K28R047.datum011.root Elkies28.K28R047.datum012.root Elkies28.K28R047.datum013.root
    9428 9429 9430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum011 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum011 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum012 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum012 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum013 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum013 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135216) =
      [(9428, 2), (9429, 2), (9430, 2)])

/-- Fully split scalar CSR row 135217, above 98347. -/
theorem row_135217 : ordinaryPi (FullData.A.row (135217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98347) := ⟨Elkies28.K28R047.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135217 : Fin 149155) 98347
    Elkies28.K28R047.datum015.translatedRoot Elkies28.K28R047.datum016.translatedRoot Elkies28.K28R047.datum017.translatedRoot
    Elkies28.K28R047.datum015.exponent Elkies28.K28R047.datum016.exponent Elkies28.K28R047.datum017.exponent
    Elkies28.K28R047.datum015.root Elkies28.K28R047.datum016.root Elkies28.K28R047.datum017.root
    9432 9433 9434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum015 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum015 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum016 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum016 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum017 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum017 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135217) =
      [(9432, 2), (9433, 2), (9434, 2)])

/-- Fully split scalar CSR row 135218, above 98429. -/
theorem row_135218 : ordinaryPi (FullData.A.row (135218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98429) := ⟨Elkies28.K28R047.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135218 : Fin 149155) 98429
    Elkies28.K28R047.datum024.translatedRoot Elkies28.K28R047.datum025.translatedRoot Elkies28.K28R047.datum026.translatedRoot
    Elkies28.K28R047.datum024.exponent Elkies28.K28R047.datum025.exponent Elkies28.K28R047.datum026.exponent
    Elkies28.K28R047.datum024.root Elkies28.K28R047.datum025.root Elkies28.K28R047.datum026.root
    9441 9442 9443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum024 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum024 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum025 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum025 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum026 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum026 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135218) =
      [(9441, 2), (9442, 2), (9443, 2)])

/-- Fully split scalar CSR row 135219, above 98543. -/
theorem row_135219 : ordinaryPi (FullData.A.row (135219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98543) := ⟨Elkies28.K28R047.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135219 : Fin 149155) 98543
    Elkies28.K28R047.datum035.translatedRoot Elkies28.K28R047.datum036.translatedRoot Elkies28.K28R047.datum037.translatedRoot
    Elkies28.K28R047.datum035.exponent Elkies28.K28R047.datum036.exponent Elkies28.K28R047.datum037.exponent
    Elkies28.K28R047.datum035.root Elkies28.K28R047.datum036.root Elkies28.K28R047.datum037.root
    9452 9453 9454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum035 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum035 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum036 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum036 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum037 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum037 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135219) =
      [(9452, 2), (9453, 2), (9454, 2)])

/-- Fully split scalar CSR row 135220, above 98597. -/
theorem row_135220 : ordinaryPi (FullData.A.row (135220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98597) := ⟨Elkies28.K28R047.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135220 : Fin 149155) 98597
    Elkies28.K28R047.datum040.translatedRoot Elkies28.K28R047.datum041.translatedRoot Elkies28.K28R047.datum042.translatedRoot
    Elkies28.K28R047.datum040.exponent Elkies28.K28R047.datum041.exponent Elkies28.K28R047.datum042.exponent
    Elkies28.K28R047.datum040.root Elkies28.K28R047.datum041.root Elkies28.K28R047.datum042.root
    9457 9458 9459
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum040 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum040 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum041 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum041 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum042 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum042 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9459, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135220) =
      [(9457, 2), (9458, 2), (9459, 2)])

/-- Fully split scalar CSR row 135221, above 98639. -/
theorem row_135221 : ordinaryPi (FullData.A.row (135221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98639) := ⟨Elkies28.K28R047.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135221 : Fin 149155) 98639
    Elkies28.K28R047.datum045.translatedRoot Elkies28.K28R047.datum046.translatedRoot Elkies28.K28R047.datum047.translatedRoot
    Elkies28.K28R047.datum045.exponent Elkies28.K28R047.datum046.exponent Elkies28.K28R047.datum047.exponent
    Elkies28.K28R047.datum045.root Elkies28.K28R047.datum046.root Elkies28.K28R047.datum047.root
    9462 9463 9464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum045 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum045 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum046 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum046 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum047 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum047 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135221) =
      [(9462, 2), (9463, 2), (9464, 2)])

/-- Fully split scalar CSR row 135222, above 98717. -/
theorem row_135222 : ordinaryPi (FullData.A.row (135222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98717) := ⟨Elkies28.K28R047.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135222 : Fin 149155) 98717
    Elkies28.K28R047.datum052.translatedRoot Elkies28.K28R047.datum053.translatedRoot Elkies28.K28R047.datum054.translatedRoot
    Elkies28.K28R047.datum052.exponent Elkies28.K28R047.datum053.exponent Elkies28.K28R047.datum054.exponent
    Elkies28.K28R047.datum052.root Elkies28.K28R047.datum053.root Elkies28.K28R047.datum054.root
    9469 9470 9471
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum052 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum052 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum053 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum053 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum054 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum054 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9471, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135222) =
      [(9469, 2), (9470, 2), (9471, 2)])

/-- Fully split scalar CSR row 135223, above 98779. -/
theorem row_135223 : ordinaryPi (FullData.A.row (135223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98779) := ⟨Elkies28.K28R047.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135223 : Fin 149155) 98779
    Elkies28.K28R047.datum057.translatedRoot Elkies28.K28R047.datum058.translatedRoot Elkies28.K28R047.datum059.translatedRoot
    Elkies28.K28R047.datum057.exponent Elkies28.K28R047.datum058.exponent Elkies28.K28R047.datum059.exponent
    Elkies28.K28R047.datum057.root Elkies28.K28R047.datum058.root Elkies28.K28R047.datum059.root
    9474 9475 9476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum057 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum057 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum058 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum058 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum059 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum059 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135223) =
      [(9474, 2), (9475, 2), (9476, 2)])

/-- Fully split scalar CSR row 135224, above 98869. -/
theorem row_135224 : ordinaryPi (FullData.A.row (135224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98869) := ⟨Elkies28.K28R047.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135224 : Fin 149155) 98869
    Elkies28.K28R047.datum065.translatedRoot Elkies28.K28R047.datum066.translatedRoot Elkies28.K28R047.datum067.translatedRoot
    Elkies28.K28R047.datum065.exponent Elkies28.K28R047.datum066.exponent Elkies28.K28R047.datum067.exponent
    Elkies28.K28R047.datum065.root Elkies28.K28R047.datum066.root Elkies28.K28R047.datum067.root
    9482 9483 9484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum065 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum065 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum066 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum066 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum067 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum067 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135224) =
      [(9482, 2), (9483, 2), (9484, 2)])

/-- Fully split scalar CSR row 135225, above 98899. -/
theorem row_135225 : ordinaryPi (FullData.A.row (135225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98899) := ⟨Elkies28.K28R047.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135225 : Fin 149155) 98899
    Elkies28.K28R047.datum070.translatedRoot Elkies28.K28R047.datum071.translatedRoot Elkies28.K28R047.datum072.translatedRoot
    Elkies28.K28R047.datum070.exponent Elkies28.K28R047.datum071.exponent Elkies28.K28R047.datum072.exponent
    Elkies28.K28R047.datum070.root Elkies28.K28R047.datum071.root Elkies28.K28R047.datum072.root
    9487 9488 9489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum070 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum070 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum071 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum071 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum072 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum072 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135225) =
      [(9487, 2), (9488, 2), (9489, 2)])

/-- Fully split scalar CSR row 135226, above 98953. -/
theorem row_135226 : ordinaryPi (FullData.A.row (135226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98953) := ⟨Elkies28.K28R047.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135226 : Fin 149155) 98953
    Elkies28.K28R047.datum078.translatedRoot Elkies28.K28R047.datum079.translatedRoot Elkies28.K28R047.datum080.translatedRoot
    Elkies28.K28R047.datum078.exponent Elkies28.K28R047.datum079.exponent Elkies28.K28R047.datum080.exponent
    Elkies28.K28R047.datum078.root Elkies28.K28R047.datum079.root Elkies28.K28R047.datum080.root
    9495 9496 9497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum078 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum078 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum079 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum079 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum080 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum080 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135226) =
      [(9495, 2), (9496, 2), (9497, 2)])

/-- Fully split scalar CSR row 135227, above 98981. -/
theorem row_135227 : ordinaryPi (FullData.A.row (135227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 98981) := ⟨Elkies28.K28R047.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135227 : Fin 149155) 98981
    Elkies28.K28R047.datum081.translatedRoot Elkies28.K28R047.datum082.translatedRoot Elkies28.K28R047.datum083.translatedRoot
    Elkies28.K28R047.datum081.exponent Elkies28.K28R047.datum082.exponent Elkies28.K28R047.datum083.exponent
    Elkies28.K28R047.datum081.root Elkies28.K28R047.datum082.root Elkies28.K28R047.datum083.root
    9498 9499 9500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum081 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum081 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum082 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum082 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum083 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum083 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135227) =
      [(9498, 2), (9499, 2), (9500, 2)])

/-- Fully split scalar CSR row 135228, above 99079. -/
theorem row_135228 : ordinaryPi (FullData.A.row (135228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 99079) := ⟨Elkies28.K28R047.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135228 : Fin 149155) 99079
    Elkies28.K28R047.datum090.translatedRoot Elkies28.K28R047.datum091.translatedRoot Elkies28.K28R047.datum092.translatedRoot
    Elkies28.K28R047.datum090.exponent Elkies28.K28R047.datum091.exponent Elkies28.K28R047.datum092.exponent
    Elkies28.K28R047.datum090.root Elkies28.K28R047.datum091.root Elkies28.K28R047.datum092.root
    9507 9508 9509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum090 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum090 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum091 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum091 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum092 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum092 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135228) =
      [(9507, 2), (9508, 2), (9509, 2)])

/-- Fully split scalar CSR row 135229, above 99391. -/
theorem row_135229 : ordinaryPi (FullData.A.row (135229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 99391) := ⟨Elkies28.K28R047.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135229 : Fin 149155) 99391
    Elkies28.K28R047.datum106.translatedRoot Elkies28.K28R047.datum107.translatedRoot Elkies28.K28R047.datum108.translatedRoot
    Elkies28.K28R047.datum106.exponent Elkies28.K28R047.datum107.exponent Elkies28.K28R047.datum108.exponent
    Elkies28.K28R047.datum106.root Elkies28.K28R047.datum107.root Elkies28.K28R047.datum108.root
    9523 9524 9525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum106 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum106 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum107 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum107 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum108 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum108 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135229) =
      [(9523, 2), (9524, 2), (9525, 2)])

/-- Fully split scalar CSR row 135230, above 99469. -/
theorem row_135230 : ordinaryPi (FullData.A.row (135230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 99469) := ⟨Elkies28.K28R047.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135230 : Fin 149155) 99469
    Elkies28.K28R047.datum114.translatedRoot Elkies28.K28R047.datum115.translatedRoot Elkies28.K28R047.datum116.translatedRoot
    Elkies28.K28R047.datum114.exponent Elkies28.K28R047.datum115.exponent Elkies28.K28R047.datum116.exponent
    Elkies28.K28R047.datum114.root Elkies28.K28R047.datum115.root Elkies28.K28R047.datum116.root
    9531 9532 9533
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum114 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum114 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum115 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum115 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum116 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum116 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9533, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135230) =
      [(9531, 2), (9532, 2), (9533, 2)])

/-- Fully split scalar CSR row 135231, above 99529. -/
theorem row_135231 : ordinaryPi (FullData.A.row (135231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 99529) := ⟨Elkies28.K28R047.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135231 : Fin 149155) 99529
    Elkies28.K28R047.datum119.translatedRoot Elkies28.K28R047.datum120.translatedRoot Elkies28.K28R047.datum121.translatedRoot
    Elkies28.K28R047.datum119.exponent Elkies28.K28R047.datum120.exponent Elkies28.K28R047.datum121.exponent
    Elkies28.K28R047.datum119.root Elkies28.K28R047.datum120.root Elkies28.K28R047.datum121.root
    9536 9537 9538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum119 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum119 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum120 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum120 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum121 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum121 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135231) =
      [(9536, 2), (9537, 2), (9538, 2)])

/-- Fully split scalar CSR row 135232, above 99559. -/
theorem row_135232 : ordinaryPi (FullData.A.row (135232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 99559) := ⟨Elkies28.K28R047.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135232 : Fin 149155) 99559
    Elkies28.K28R047.datum123.translatedRoot Elkies28.K28R047.datum124.translatedRoot Elkies28.K28R047.datum125.translatedRoot
    Elkies28.K28R047.datum123.exponent Elkies28.K28R047.datum124.exponent Elkies28.K28R047.datum125.exponent
    Elkies28.K28R047.datum123.root Elkies28.K28R047.datum124.root Elkies28.K28R047.datum125.root
    9540 9541 9542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum123 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum123 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum124 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum124 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum125 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum125 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135232) =
      [(9540, 2), (9541, 2), (9542, 2)])

/-- Fully split scalar CSR row 135233, above 99563. -/
theorem row_135233 : ordinaryPi (FullData.A.row (135233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 99563) := ⟨Elkies28.K28R047.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135233 : Fin 149155) 99563
    Elkies28.K28R047.datum126.translatedRoot Elkies28.K28R047.datum127.translatedRoot Elkies28.K28R047.datum128.translatedRoot
    Elkies28.K28R047.datum126.exponent Elkies28.K28R047.datum127.exponent Elkies28.K28R047.datum128.exponent
    Elkies28.K28R047.datum126.root Elkies28.K28R047.datum127.root Elkies28.K28R047.datum128.root
    9543 9544 9545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum126 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum126 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum127 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum127 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum128 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum128 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135233) =
      [(9543, 2), (9544, 2), (9545, 2)])

/-- Fully split scalar CSR row 135234, above 99713. -/
theorem row_135234 : ordinaryPi (FullData.A.row (135234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 99713) := ⟨Elkies28.K28R047.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135234 : Fin 149155) 99713
    Elkies28.K28R047.datum136.translatedRoot Elkies28.K28R047.datum137.translatedRoot Elkies28.K28R047.datum138.translatedRoot
    Elkies28.K28R047.datum136.exponent Elkies28.K28R047.datum137.exponent Elkies28.K28R047.datum138.exponent
    Elkies28.K28R047.datum136.root Elkies28.K28R047.datum137.root Elkies28.K28R047.datum138.root
    9553 9554 9555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum136 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum136 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum137 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum137 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum138 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum138 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135234) =
      [(9553, 2), (9554, 2), (9555, 2)])

/-- Fully split scalar CSR row 135235, above 99817. -/
theorem row_135235 : ordinaryPi (FullData.A.row (135235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 99817) := ⟨Elkies28.K28R047.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135235 : Fin 149155) 99817
    Elkies28.K28R047.datum142.translatedRoot Elkies28.K28R047.datum143.translatedRoot Elkies28.K28R047.datum144.translatedRoot
    Elkies28.K28R047.datum142.exponent Elkies28.K28R047.datum143.exponent Elkies28.K28R047.datum144.exponent
    Elkies28.K28R047.datum142.root Elkies28.K28R047.datum143.root Elkies28.K28R047.datum144.root
    9559 9560 9561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum142 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum142 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum143 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum143 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum144 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum144 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135235) =
      [(9559, 2), (9560, 2), (9561, 2)])

/-- Fully split scalar CSR row 135236, above 99829. -/
theorem row_135236 : ordinaryPi (FullData.A.row (135236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 99829) := ⟨Elkies28.K28R047.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135236 : Fin 149155) 99829
    Elkies28.K28R047.datum146.translatedRoot Elkies28.K28R047.datum147.translatedRoot Elkies28.K28R047.datum148.translatedRoot
    Elkies28.K28R047.datum146.exponent Elkies28.K28R047.datum147.exponent Elkies28.K28R047.datum148.exponent
    Elkies28.K28R047.datum146.root Elkies28.K28R047.datum147.root Elkies28.K28R047.datum148.root
    9563 9564 9565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum146 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum146 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum147 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum147 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum148 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum148 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135236) =
      [(9563, 2), (9564, 2), (9565, 2)])

/-- Fully split scalar CSR row 135237, above 99971. -/
theorem row_135237 : ordinaryPi (FullData.A.row (135237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 99971) := ⟨Elkies28.K28R047.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135237 : Fin 149155) 99971
    Elkies28.K28R047.datum158.translatedRoot Elkies28.K28R047.datum159.translatedRoot Elkies28.K28R047.datum160.translatedRoot
    Elkies28.K28R047.datum158.exponent Elkies28.K28R047.datum159.exponent Elkies28.K28R047.datum160.exponent
    Elkies28.K28R047.datum158.root Elkies28.K28R047.datum159.root Elkies28.K28R047.datum160.root
    9575 9576 9577
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum158 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum158 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum159 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum159 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum160 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum160 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9577, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135237) =
      [(9575, 2), (9576, 2), (9577, 2)])

/-- Fully split scalar CSR row 135238, above 100043. -/
theorem row_135238 : ordinaryPi (FullData.A.row (135238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 100043) := ⟨Elkies28.K28R047.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135238 : Fin 149155) 100043
    Elkies28.K28R047.datum163.translatedRoot Elkies28.K28R047.datum164.translatedRoot Elkies28.K28R047.datum165.translatedRoot
    Elkies28.K28R047.datum163.exponent Elkies28.K28R047.datum164.exponent Elkies28.K28R047.datum165.exponent
    Elkies28.K28R047.datum163.root Elkies28.K28R047.datum164.root Elkies28.K28R047.datum165.root
    9580 9581 9582
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum163 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum163 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum164 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum164 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum165 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum165 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9582, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135238) =
      [(9580, 2), (9581, 2), (9582, 2)])

/-- Fully split scalar CSR row 135239, above 100057. -/
theorem row_135239 : ordinaryPi (FullData.A.row (135239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 100057) := ⟨Elkies28.K28R047.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135239 : Fin 149155) 100057
    Elkies28.K28R047.datum167.translatedRoot Elkies28.K28R047.datum168.translatedRoot Elkies28.K28R047.datum169.translatedRoot
    Elkies28.K28R047.datum167.exponent Elkies28.K28R047.datum168.exponent Elkies28.K28R047.datum169.exponent
    Elkies28.K28R047.datum167.root Elkies28.K28R047.datum168.root Elkies28.K28R047.datum169.root
    9584 9585 9586
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum167 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum167 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum168 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum168 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum169 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum169 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9586, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135239) =
      [(9584, 2), (9585, 2), (9586, 2)])

/-- Fully split scalar CSR row 135240, above 100183. -/
theorem row_135240 : ordinaryPi (FullData.A.row (135240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 100183) := ⟨Elkies28.K28R047.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135240 : Fin 149155) 100183
    Elkies28.K28R047.datum175.translatedRoot Elkies28.K28R047.datum176.translatedRoot Elkies28.K28R047.datum177.translatedRoot
    Elkies28.K28R047.datum175.exponent Elkies28.K28R047.datum176.exponent Elkies28.K28R047.datum177.exponent
    Elkies28.K28R047.datum175.root Elkies28.K28R047.datum176.root Elkies28.K28R047.datum177.root
    9592 9593 9594
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum175 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum175 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum176 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum176 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum177 ∈ Elkies28.K28C047.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum177 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9594, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135240) =
      [(9592, 2), (9593, 2), (9594, 2)])

/-- Fully split scalar CSR row 135241, above 100403. -/
theorem row_135241 : ordinaryPi (FullData.A.row (135241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 100403) := ⟨Elkies28.K28R047.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135241 : Fin 149155) 100403
    Elkies28.K28R047.datum191.translatedRoot Elkies28.K28R047.datum192.translatedRoot Elkies28.K28R047.datum193.translatedRoot
    Elkies28.K28R047.datum191.exponent Elkies28.K28R047.datum192.exponent Elkies28.K28R047.datum193.exponent
    Elkies28.K28R047.datum191.root Elkies28.K28R047.datum192.root Elkies28.K28R047.datum193.root
    9608 9609 9610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum191 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum191 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum192 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum192 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum193 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum193 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135241) =
      [(9608, 2), (9609, 2), (9610, 2)])

/-- Fully split scalar CSR row 135242, above 100519. -/
theorem row_135242 : ordinaryPi (FullData.A.row (135242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 100519) := ⟨Elkies28.K28R047.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135242 : Fin 149155) 100519
    Elkies28.K28R047.datum199.translatedRoot Elkies28.K28R048.datum000.translatedRoot Elkies28.K28R048.datum001.translatedRoot
    Elkies28.K28R047.datum199.exponent Elkies28.K28R048.datum000.exponent Elkies28.K28R048.datum001.exponent
    Elkies28.K28R047.datum199.root Elkies28.K28R048.datum000.root Elkies28.K28R048.datum001.root
    9616 9617 9618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum199 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum199 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R047.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum000 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum000 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum001 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum001 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135242) =
      [(9616, 2), (9617, 2), (9618, 2)])

/-- Fully split scalar CSR row 135243, above 100741. -/
theorem row_135243 : ordinaryPi (FullData.A.row (135243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 100741) := ⟨Elkies28.K28R048.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135243 : Fin 149155) 100741
    Elkies28.K28R048.datum009.translatedRoot Elkies28.K28R048.datum010.translatedRoot Elkies28.K28R048.datum011.translatedRoot
    Elkies28.K28R048.datum009.exponent Elkies28.K28R048.datum010.exponent Elkies28.K28R048.datum011.exponent
    Elkies28.K28R048.datum009.root Elkies28.K28R048.datum010.root Elkies28.K28R048.datum011.root
    9626 9627 9628
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum009 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum009 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum010 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum010 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum011 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum011 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9628, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135243) =
      [(9626, 2), (9627, 2), (9628, 2)])

/-- Fully split scalar CSR row 135244, above 100799. -/
theorem row_135244 : ordinaryPi (FullData.A.row (135244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 100799) := ⟨Elkies28.K28R048.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135244 : Fin 149155) 100799
    Elkies28.K28R048.datum012.translatedRoot Elkies28.K28R048.datum013.translatedRoot Elkies28.K28R048.datum014.translatedRoot
    Elkies28.K28R048.datum012.exponent Elkies28.K28R048.datum013.exponent Elkies28.K28R048.datum014.exponent
    Elkies28.K28R048.datum012.root Elkies28.K28R048.datum013.root Elkies28.K28R048.datum014.root
    9629 9630 9631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum012 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum012 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum013 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum013 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum014 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum014 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135244) =
      [(9629, 2), (9630, 2), (9631, 2)])

/-- Fully split scalar CSR row 135245, above 100913. -/
theorem row_135245 : ordinaryPi (FullData.A.row (135245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 100913) := ⟨Elkies28.K28R048.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135245 : Fin 149155) 100913
    Elkies28.K28R048.datum019.translatedRoot Elkies28.K28R048.datum020.translatedRoot Elkies28.K28R048.datum021.translatedRoot
    Elkies28.K28R048.datum019.exponent Elkies28.K28R048.datum020.exponent Elkies28.K28R048.datum021.exponent
    Elkies28.K28R048.datum019.root Elkies28.K28R048.datum020.root Elkies28.K28R048.datum021.root
    9636 9637 9638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum019 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum019 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum020 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum020 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum021 ∈ Elkies28.K28C048.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum021 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R048.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨9638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135245) =
      [(9636, 2), (9637, 2), (9638, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
