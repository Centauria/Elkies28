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
/-- Fully split scalar CSR row 146246, above 959773. -/
theorem row_146246 : ordinaryPi (FullData.A.row (146246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 959773) := ⟨Elkies28.K28Z028.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146246 : Fin 149155) 959773
    Elkies28.K28Z028.datum093.translatedRoot Elkies28.K28Z028.datum094.translatedRoot Elkies28.K28Z028.datum095.translatedRoot
    Elkies28.K28Z028.datum093.exponent Elkies28.K28Z028.datum094.exponent Elkies28.K28Z028.datum095.exponent
    Elkies28.K28Z028.datum093.root Elkies28.K28Z028.datum094.root Elkies28.K28Z028.datum095.root
    75510 75511 75512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum093 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum093 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum093 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum094 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum094 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum094 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum095 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum095 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum095 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146246) =
      [(75510, 2), (75511, 2), (75512, 2)])

/-- Fully split scalar CSR row 146247, above 959831. -/
theorem row_146247 : ordinaryPi (FullData.A.row (146247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 959831) := ⟨Elkies28.K28Z028.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146247 : Fin 149155) 959831
    Elkies28.K28Z028.datum097.translatedRoot Elkies28.K28Z028.datum098.translatedRoot Elkies28.K28Z028.datum099.translatedRoot
    Elkies28.K28Z028.datum097.exponent Elkies28.K28Z028.datum098.exponent Elkies28.K28Z028.datum099.exponent
    Elkies28.K28Z028.datum097.root Elkies28.K28Z028.datum098.root Elkies28.K28Z028.datum099.root
    75514 75515 75516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum097 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum097 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum097 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum098 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum098 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum098 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum099 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum099 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum099 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146247) =
      [(75514, 2), (75515, 2), (75516, 2)])

/-- Fully split scalar CSR row 146248, above 959867. -/
theorem row_146248 : ordinaryPi (FullData.A.row (146248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 959867) := ⟨Elkies28.K28Z028.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146248 : Fin 149155) 959867
    Elkies28.K28Z028.datum101.translatedRoot Elkies28.K28Z028.datum102.translatedRoot Elkies28.K28Z028.datum103.translatedRoot
    Elkies28.K28Z028.datum101.exponent Elkies28.K28Z028.datum102.exponent Elkies28.K28Z028.datum103.exponent
    Elkies28.K28Z028.datum101.root Elkies28.K28Z028.datum102.root Elkies28.K28Z028.datum103.root
    75518 75519 75520
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum101 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum101 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum101 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum102 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum102 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum102 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum103 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum103 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum103 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75520, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146248) =
      [(75518, 2), (75519, 2), (75520, 2)])

/-- Fully split scalar CSR row 146249, above 959941. -/
theorem row_146249 : ordinaryPi (FullData.A.row (146249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 959941) := ⟨Elkies28.K28Z028.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146249 : Fin 149155) 959941
    Elkies28.K28Z028.datum107.translatedRoot Elkies28.K28Z028.datum108.translatedRoot Elkies28.K28Z028.datum109.translatedRoot
    Elkies28.K28Z028.datum107.exponent Elkies28.K28Z028.datum108.exponent Elkies28.K28Z028.datum109.exponent
    Elkies28.K28Z028.datum107.root Elkies28.K28Z028.datum108.root Elkies28.K28Z028.datum109.root
    75524 75525 75526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum107 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum107 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum107 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum108 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum108 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum108 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum109 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum109 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum109 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146249) =
      [(75524, 2), (75525, 2), (75526, 2)])

/-- Fully split scalar CSR row 146250, above 959947. -/
theorem row_146250 : ordinaryPi (FullData.A.row (146250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 959947) := ⟨Elkies28.K28Z028.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146250 : Fin 149155) 959947
    Elkies28.K28Z028.datum110.translatedRoot Elkies28.K28Z028.datum111.translatedRoot Elkies28.K28Z028.datum112.translatedRoot
    Elkies28.K28Z028.datum110.exponent Elkies28.K28Z028.datum111.exponent Elkies28.K28Z028.datum112.exponent
    Elkies28.K28Z028.datum110.root Elkies28.K28Z028.datum111.root Elkies28.K28Z028.datum112.root
    75527 75528 75529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum110 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum110 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum110 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum111 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum111 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum111 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum112 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum112 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum112 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146250) =
      [(75527, 2), (75528, 2), (75529, 2)])

/-- Fully split scalar CSR row 146251, above 959969. -/
theorem row_146251 : ordinaryPi (FullData.A.row (146251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 959969) := ⟨Elkies28.K28Z028.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146251 : Fin 149155) 959969
    Elkies28.K28Z028.datum113.translatedRoot Elkies28.K28Z028.datum114.translatedRoot Elkies28.K28Z028.datum115.translatedRoot
    Elkies28.K28Z028.datum113.exponent Elkies28.K28Z028.datum114.exponent Elkies28.K28Z028.datum115.exponent
    Elkies28.K28Z028.datum113.root Elkies28.K28Z028.datum114.root Elkies28.K28Z028.datum115.root
    75530 75531 75532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum113 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum113 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum113 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum114 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum114 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum114 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum115 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum115 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum115 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146251) =
      [(75530, 2), (75531, 2), (75532, 2)])

/-- Fully split scalar CSR row 146252, above 960077. -/
theorem row_146252 : ordinaryPi (FullData.A.row (146252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 960077) := ⟨Elkies28.K28Z028.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146252 : Fin 149155) 960077
    Elkies28.K28Z028.datum118.translatedRoot Elkies28.K28Z028.datum119.translatedRoot Elkies28.K28Z028.datum120.translatedRoot
    Elkies28.K28Z028.datum118.exponent Elkies28.K28Z028.datum119.exponent Elkies28.K28Z028.datum120.exponent
    Elkies28.K28Z028.datum118.root Elkies28.K28Z028.datum119.root Elkies28.K28Z028.datum120.root
    75535 75536 75537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum118 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum118 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum118 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum119 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum119 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum119 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum120 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum120 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum120 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146252) =
      [(75535, 2), (75536, 2), (75537, 2)])

/-- Fully split scalar CSR row 146253, above 960173. -/
theorem row_146253 : ordinaryPi (FullData.A.row (146253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 960173) := ⟨Elkies28.K28Z028.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146253 : Fin 149155) 960173
    Elkies28.K28Z028.datum126.translatedRoot Elkies28.K28Z028.datum127.translatedRoot Elkies28.K28Z028.datum128.translatedRoot
    Elkies28.K28Z028.datum126.exponent Elkies28.K28Z028.datum127.exponent Elkies28.K28Z028.datum128.exponent
    Elkies28.K28Z028.datum126.root Elkies28.K28Z028.datum127.root Elkies28.K28Z028.datum128.root
    75543 75544 75545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum126 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum126 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum126 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum127 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum127 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum127 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum128 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum128 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum128 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146253) =
      [(75543, 2), (75544, 2), (75545, 2)])

/-- Fully split scalar CSR row 146254, above 960217. -/
theorem row_146254 : ordinaryPi (FullData.A.row (146254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 960217) := ⟨Elkies28.K28Z028.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146254 : Fin 149155) 960217
    Elkies28.K28Z028.datum129.translatedRoot Elkies28.K28Z028.datum130.translatedRoot Elkies28.K28Z028.datum131.translatedRoot
    Elkies28.K28Z028.datum129.exponent Elkies28.K28Z028.datum130.exponent Elkies28.K28Z028.datum131.exponent
    Elkies28.K28Z028.datum129.root Elkies28.K28Z028.datum130.root Elkies28.K28Z028.datum131.root
    75546 75547 75548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum129 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum129 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum129 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum130 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum130 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum130 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum131 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum131 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum131 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146254) =
      [(75546, 2), (75547, 2), (75548, 2)])

/-- Fully split scalar CSR row 146255, above 960229. -/
theorem row_146255 : ordinaryPi (FullData.A.row (146255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 960229) := ⟨Elkies28.K28Z028.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146255 : Fin 149155) 960229
    Elkies28.K28Z028.datum132.translatedRoot Elkies28.K28Z028.datum133.translatedRoot Elkies28.K28Z028.datum134.translatedRoot
    Elkies28.K28Z028.datum132.exponent Elkies28.K28Z028.datum133.exponent Elkies28.K28Z028.datum134.exponent
    Elkies28.K28Z028.datum132.root Elkies28.K28Z028.datum133.root Elkies28.K28Z028.datum134.root
    75549 75550 75551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum132 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum132 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum132 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum133 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum133 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum133 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum134 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum134 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum134 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146255) =
      [(75549, 2), (75550, 2), (75551, 2)])

/-- Fully split scalar CSR row 146256, above 960259. -/
theorem row_146256 : ordinaryPi (FullData.A.row (146256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 960259) := ⟨Elkies28.K28Z028.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146256 : Fin 149155) 960259
    Elkies28.K28Z028.datum136.translatedRoot Elkies28.K28Z028.datum137.translatedRoot Elkies28.K28Z028.datum138.translatedRoot
    Elkies28.K28Z028.datum136.exponent Elkies28.K28Z028.datum137.exponent Elkies28.K28Z028.datum138.exponent
    Elkies28.K28Z028.datum136.root Elkies28.K28Z028.datum137.root Elkies28.K28Z028.datum138.root
    75553 75554 75555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum136 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum136 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum136 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum137 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum137 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum137 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum138 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum138 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum138 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146256) =
      [(75553, 2), (75554, 2), (75555, 2)])

/-- Fully split scalar CSR row 146257, above 960353. -/
theorem row_146257 : ordinaryPi (FullData.A.row (146257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 960353) := ⟨Elkies28.K28Z028.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146257 : Fin 149155) 960353
    Elkies28.K28Z028.datum142.translatedRoot Elkies28.K28Z028.datum143.translatedRoot Elkies28.K28Z028.datum144.translatedRoot
    Elkies28.K28Z028.datum142.exponent Elkies28.K28Z028.datum143.exponent Elkies28.K28Z028.datum144.exponent
    Elkies28.K28Z028.datum142.root Elkies28.K28Z028.datum143.root Elkies28.K28Z028.datum144.root
    75559 75560 75561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum142 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum142 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum142 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum143 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum143 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum143 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum144 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum144 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum144 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146257) =
      [(75559, 2), (75560, 2), (75561, 2)])

/-- Fully split scalar CSR row 146258, above 960467. -/
theorem row_146258 : ordinaryPi (FullData.A.row (146258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 960467) := ⟨Elkies28.K28Z028.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146258 : Fin 149155) 960467
    Elkies28.K28Z028.datum149.translatedRoot Elkies28.K28Z028.datum150.translatedRoot Elkies28.K28Z028.datum151.translatedRoot
    Elkies28.K28Z028.datum149.exponent Elkies28.K28Z028.datum150.exponent Elkies28.K28Z028.datum151.exponent
    Elkies28.K28Z028.datum149.root Elkies28.K28Z028.datum150.root Elkies28.K28Z028.datum151.root
    75566 75567 75568
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum149 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum149 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum149 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum150 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum150 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum150 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum151 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum151 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum151 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75568, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146258) =
      [(75566, 2), (75567, 2), (75568, 2)])

/-- Fully split scalar CSR row 146259, above 960667. -/
theorem row_146259 : ordinaryPi (FullData.A.row (146259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 960667) := ⟨Elkies28.K28Z028.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146259 : Fin 149155) 960667
    Elkies28.K28Z028.datum159.translatedRoot Elkies28.K28Z028.datum160.translatedRoot Elkies28.K28Z028.datum161.translatedRoot
    Elkies28.K28Z028.datum159.exponent Elkies28.K28Z028.datum160.exponent Elkies28.K28Z028.datum161.exponent
    Elkies28.K28Z028.datum159.root Elkies28.K28Z028.datum160.root Elkies28.K28Z028.datum161.root
    75576 75577 75578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum159 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum159 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum159 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum160 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum160 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum160 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum161 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum161 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum161 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146259) =
      [(75576, 2), (75577, 2), (75578, 2)])

/-- Fully split scalar CSR row 146260, above 960677. -/
theorem row_146260 : ordinaryPi (FullData.A.row (146260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 960677) := ⟨Elkies28.K28Z028.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146260 : Fin 149155) 960677
    Elkies28.K28Z028.datum162.translatedRoot Elkies28.K28Z028.datum163.translatedRoot Elkies28.K28Z028.datum164.translatedRoot
    Elkies28.K28Z028.datum162.exponent Elkies28.K28Z028.datum163.exponent Elkies28.K28Z028.datum164.exponent
    Elkies28.K28Z028.datum162.root Elkies28.K28Z028.datum163.root Elkies28.K28Z028.datum164.root
    75579 75580 75581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum162 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum162 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum162 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum163 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum163 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum163 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum164 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum164 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum164 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146260) =
      [(75579, 2), (75580, 2), (75581, 2)])

/-- Fully split scalar CSR row 146261, above 960737. -/
theorem row_146261 : ordinaryPi (FullData.A.row (146261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 960737) := ⟨Elkies28.K28Z028.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146261 : Fin 149155) 960737
    Elkies28.K28Z028.datum168.translatedRoot Elkies28.K28Z028.datum169.translatedRoot Elkies28.K28Z028.datum170.translatedRoot
    Elkies28.K28Z028.datum168.exponent Elkies28.K28Z028.datum169.exponent Elkies28.K28Z028.datum170.exponent
    Elkies28.K28Z028.datum168.root Elkies28.K28Z028.datum169.root Elkies28.K28Z028.datum170.root
    75585 75586 75587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum168 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum168 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum168 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum169 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum169 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum169 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum170 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum170 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum170 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146261) =
      [(75585, 2), (75586, 2), (75587, 2)])

/-- Fully split scalar CSR row 146262, above 960937. -/
theorem row_146262 : ordinaryPi (FullData.A.row (146262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 960937) := ⟨Elkies28.K28Z028.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146262 : Fin 149155) 960937
    Elkies28.K28Z028.datum174.translatedRoot Elkies28.K28Z028.datum175.translatedRoot Elkies28.K28Z028.datum176.translatedRoot
    Elkies28.K28Z028.datum174.exponent Elkies28.K28Z028.datum175.exponent Elkies28.K28Z028.datum176.exponent
    Elkies28.K28Z028.datum174.root Elkies28.K28Z028.datum175.root Elkies28.K28Z028.datum176.root
    75591 75592 75593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum174 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum174 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum174 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum175 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum175 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum175 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum176 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum176 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum176 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146262) =
      [(75591, 2), (75592, 2), (75593, 2)])

/-- Fully split scalar CSR row 146263, above 960991. -/
theorem row_146263 : ordinaryPi (FullData.A.row (146263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 960991) := ⟨Elkies28.K28Z028.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146263 : Fin 149155) 960991
    Elkies28.K28Z028.datum181.translatedRoot Elkies28.K28Z028.datum182.translatedRoot Elkies28.K28Z028.datum183.translatedRoot
    Elkies28.K28Z028.datum181.exponent Elkies28.K28Z028.datum182.exponent Elkies28.K28Z028.datum183.exponent
    Elkies28.K28Z028.datum181.root Elkies28.K28Z028.datum182.root Elkies28.K28Z028.datum183.root
    75598 75599 75600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum181 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum181 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum181 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum182 ∈ Elkies28.K28C377.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum182 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum182 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum183 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum183 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum183 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146263) =
      [(75598, 2), (75599, 2), (75600, 2)])

/-- Fully split scalar CSR row 146264, above 961021. -/
theorem row_146264 : ordinaryPi (FullData.A.row (146264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961021) := ⟨Elkies28.K28Z028.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146264 : Fin 149155) 961021
    Elkies28.K28Z028.datum185.translatedRoot Elkies28.K28Z028.datum186.translatedRoot Elkies28.K28Z028.datum187.translatedRoot
    Elkies28.K28Z028.datum185.exponent Elkies28.K28Z028.datum186.exponent Elkies28.K28Z028.datum187.exponent
    Elkies28.K28Z028.datum185.root Elkies28.K28Z028.datum186.root Elkies28.K28Z028.datum187.root
    75602 75603 75604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum185 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum185 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum185 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum186 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum186 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum186 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum187 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum187 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum187 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146264) =
      [(75602, 2), (75603, 2), (75604, 2)])

/-- Fully split scalar CSR row 146265, above 961097. -/
theorem row_146265 : ordinaryPi (FullData.A.row (146265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961097) := ⟨Elkies28.K28Z028.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146265 : Fin 149155) 961097
    Elkies28.K28Z028.datum195.translatedRoot Elkies28.K28Z028.datum196.translatedRoot Elkies28.K28Z028.datum197.translatedRoot
    Elkies28.K28Z028.datum195.exponent Elkies28.K28Z028.datum196.exponent Elkies28.K28Z028.datum197.exponent
    Elkies28.K28Z028.datum195.root Elkies28.K28Z028.datum196.root Elkies28.K28Z028.datum197.root
    75612 75613 75614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum195 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum195 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum195 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum196 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum196 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum196 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum197 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum197 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum197 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146265) =
      [(75612, 2), (75613, 2), (75614, 2)])

/-- Fully split scalar CSR row 146266, above 961157. -/
theorem row_146266 : ordinaryPi (FullData.A.row (146266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961157) := ⟨Elkies28.K28Z028.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146266 : Fin 149155) 961157
    Elkies28.K28Z028.datum203.translatedRoot Elkies28.K28Z028.datum204.translatedRoot Elkies28.K28Z028.datum205.translatedRoot
    Elkies28.K28Z028.datum203.exponent Elkies28.K28Z028.datum204.exponent Elkies28.K28Z028.datum205.exponent
    Elkies28.K28Z028.datum203.root Elkies28.K28Z028.datum204.root Elkies28.K28Z028.datum205.root
    75620 75621 75622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum203 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum203 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum203 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum204 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum204 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum204 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum205 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum205 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum205 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146266) =
      [(75620, 2), (75621, 2), (75622, 2)])

/-- Fully split scalar CSR row 146267, above 961201. -/
theorem row_146267 : ordinaryPi (FullData.A.row (146267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961201) := ⟨Elkies28.K28Z028.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146267 : Fin 149155) 961201
    Elkies28.K28Z028.datum208.translatedRoot Elkies28.K28Z028.datum209.translatedRoot Elkies28.K28Z028.datum210.translatedRoot
    Elkies28.K28Z028.datum208.exponent Elkies28.K28Z028.datum209.exponent Elkies28.K28Z028.datum210.exponent
    Elkies28.K28Z028.datum208.root Elkies28.K28Z028.datum209.root Elkies28.K28Z028.datum210.root
    75625 75626 75627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum208 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum208 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum208 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum209 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum209 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum209 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum210 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum210 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum210 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146267) =
      [(75625, 2), (75626, 2), (75627, 2)])

/-- Fully split scalar CSR row 146268, above 961243. -/
theorem row_146268 : ordinaryPi (FullData.A.row (146268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961243) := ⟨Elkies28.K28Z028.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146268 : Fin 149155) 961243
    Elkies28.K28Z028.datum211.translatedRoot Elkies28.K28Z028.datum212.translatedRoot Elkies28.K28Z028.datum213.translatedRoot
    Elkies28.K28Z028.datum211.exponent Elkies28.K28Z028.datum212.exponent Elkies28.K28Z028.datum213.exponent
    Elkies28.K28Z028.datum211.root Elkies28.K28Z028.datum212.root Elkies28.K28Z028.datum213.root
    75628 75629 75630
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum211 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum211 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum211 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum212 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum212 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum212 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum213 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum213 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum213 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75630, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146268) =
      [(75628, 2), (75629, 2), (75630, 2)])

/-- Fully split scalar CSR row 146269, above 961339. -/
theorem row_146269 : ordinaryPi (FullData.A.row (146269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961339) := ⟨Elkies28.K28Z028.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146269 : Fin 149155) 961339
    Elkies28.K28Z028.datum216.translatedRoot Elkies28.K28Z028.datum217.translatedRoot Elkies28.K28Z028.datum218.translatedRoot
    Elkies28.K28Z028.datum216.exponent Elkies28.K28Z028.datum217.exponent Elkies28.K28Z028.datum218.exponent
    Elkies28.K28Z028.datum216.root Elkies28.K28Z028.datum217.root Elkies28.K28Z028.datum218.root
    75633 75634 75635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum216 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum216 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum216 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum217 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum217 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum217 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum218 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum218 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum218 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146269) =
      [(75633, 2), (75634, 2), (75635, 2)])

/-- Fully split scalar CSR row 146270, above 961547. -/
theorem row_146270 : ordinaryPi (FullData.A.row (146270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961547) := ⟨Elkies28.K28Z028.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146270 : Fin 149155) 961547
    Elkies28.K28Z028.datum230.translatedRoot Elkies28.K28Z028.datum231.translatedRoot Elkies28.K28Z028.datum232.translatedRoot
    Elkies28.K28Z028.datum230.exponent Elkies28.K28Z028.datum231.exponent Elkies28.K28Z028.datum232.exponent
    Elkies28.K28Z028.datum230.root Elkies28.K28Z028.datum231.root Elkies28.K28Z028.datum232.root
    75647 75648 75649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum230 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum230 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum230 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum231 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum231 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum231 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum232 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum232 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum232 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146270) =
      [(75647, 2), (75648, 2), (75649, 2)])

/-- Fully split scalar CSR row 146271, above 961619. -/
theorem row_146271 : ordinaryPi (FullData.A.row (146271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961619) := ⟨Elkies28.K28Z028.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146271 : Fin 149155) 961619
    Elkies28.K28Z028.datum235.translatedRoot Elkies28.K28Z028.datum236.translatedRoot Elkies28.K28Z028.datum237.translatedRoot
    Elkies28.K28Z028.datum235.exponent Elkies28.K28Z028.datum236.exponent Elkies28.K28Z028.datum237.exponent
    Elkies28.K28Z028.datum235.root Elkies28.K28Z028.datum236.root Elkies28.K28Z028.datum237.root
    75652 75653 75654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum235 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum235 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum235 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum236 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum236 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum236 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum237 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum237 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum237 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146271) =
      [(75652, 2), (75653, 2), (75654, 2)])

/-- Fully split scalar CSR row 146272, above 961747. -/
theorem row_146272 : ordinaryPi (FullData.A.row (146272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961747) := ⟨Elkies28.K28Z028.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146272 : Fin 149155) 961747
    Elkies28.K28Z028.datum249.translatedRoot Elkies28.K28Z028.datum250.translatedRoot Elkies28.K28Z028.datum251.translatedRoot
    Elkies28.K28Z028.datum249.exponent Elkies28.K28Z028.datum250.exponent Elkies28.K28Z028.datum251.exponent
    Elkies28.K28Z028.datum249.root Elkies28.K28Z028.datum250.root Elkies28.K28Z028.datum251.root
    75666 75667 75668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum249 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum249 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum249 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum250 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum250 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum250 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum251 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum251 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum251 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146272) =
      [(75666, 2), (75667, 2), (75668, 2)])

/-- Fully split scalar CSR row 146273, above 961813. -/
theorem row_146273 : ordinaryPi (FullData.A.row (146273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961813) := ⟨Elkies28.K28Z028.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146273 : Fin 149155) 961813
    Elkies28.K28Z028.datum258.translatedRoot Elkies28.K28Z028.datum259.translatedRoot Elkies28.K28Z028.datum260.translatedRoot
    Elkies28.K28Z028.datum258.exponent Elkies28.K28Z028.datum259.exponent Elkies28.K28Z028.datum260.exponent
    Elkies28.K28Z028.datum258.root Elkies28.K28Z028.datum259.root Elkies28.K28Z028.datum260.root
    75675 75676 75677
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum258 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum258 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum258 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum259 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum259 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum259 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum260 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum260 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum260 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75677, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146273) =
      [(75675, 2), (75676, 2), (75677, 2)])

/-- Fully split scalar CSR row 146274, above 961841. -/
theorem row_146274 : ordinaryPi (FullData.A.row (146274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961841) := ⟨Elkies28.K28Z028.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146274 : Fin 149155) 961841
    Elkies28.K28Z028.datum261.translatedRoot Elkies28.K28Z028.datum262.translatedRoot Elkies28.K28Z028.datum263.translatedRoot
    Elkies28.K28Z028.datum261.exponent Elkies28.K28Z028.datum262.exponent Elkies28.K28Z028.datum263.exponent
    Elkies28.K28Z028.datum261.root Elkies28.K28Z028.datum262.root Elkies28.K28Z028.datum263.root
    75678 75679 75680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum261 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum261 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum261 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum262 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum262 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum262 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum263 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum263 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum263 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146274) =
      [(75678, 2), (75679, 2), (75680, 2)])

/-- Fully split scalar CSR row 146275, above 961937. -/
theorem row_146275 : ordinaryPi (FullData.A.row (146275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961937) := ⟨Elkies28.K28Z028.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146275 : Fin 149155) 961937
    Elkies28.K28Z028.datum266.translatedRoot Elkies28.K28Z028.datum267.translatedRoot Elkies28.K28Z028.datum268.translatedRoot
    Elkies28.K28Z028.datum266.exponent Elkies28.K28Z028.datum267.exponent Elkies28.K28Z028.datum268.exponent
    Elkies28.K28Z028.datum266.root Elkies28.K28Z028.datum267.root Elkies28.K28Z028.datum268.root
    75683 75684 75685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum266 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum266 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum266 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum267 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum267 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum267 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum268 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum268 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum268 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146275) =
      [(75683, 2), (75684, 2), (75685, 2)])

/-- Fully split scalar CSR row 146276, above 961957. -/
theorem row_146276 : ordinaryPi (FullData.A.row (146276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 961957) := ⟨Elkies28.K28Z028.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146276 : Fin 149155) 961957
    Elkies28.K28Z028.datum270.translatedRoot Elkies28.K28Z028.datum271.translatedRoot Elkies28.K28Z028.datum272.translatedRoot
    Elkies28.K28Z028.datum270.exponent Elkies28.K28Z028.datum271.exponent Elkies28.K28Z028.datum272.exponent
    Elkies28.K28Z028.datum270.root Elkies28.K28Z028.datum271.root Elkies28.K28Z028.datum272.root
    75687 75688 75689
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum270 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum270 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum270 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum271 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum271 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum271 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum272 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum272 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum272 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75689, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146276) =
      [(75687, 2), (75688, 2), (75689, 2)])

/-- Fully split scalar CSR row 146277, above 962119. -/
theorem row_146277 : ordinaryPi (FullData.A.row (146277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962119) := ⟨Elkies28.K28Z028.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146277 : Fin 149155) 962119
    Elkies28.K28Z028.datum282.translatedRoot Elkies28.K28Z028.datum283.translatedRoot Elkies28.K28Z028.datum284.translatedRoot
    Elkies28.K28Z028.datum282.exponent Elkies28.K28Z028.datum283.exponent Elkies28.K28Z028.datum284.exponent
    Elkies28.K28Z028.datum282.root Elkies28.K28Z028.datum283.root Elkies28.K28Z028.datum284.root
    75699 75700 75701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum282 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum282 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum282 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum283 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum283 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum283 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum284 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum284 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum284 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146277) =
      [(75699, 2), (75700, 2), (75701, 2)])

/-- Fully split scalar CSR row 146278, above 962243. -/
theorem row_146278 : ordinaryPi (FullData.A.row (146278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962243) := ⟨Elkies28.K28Z028.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146278 : Fin 149155) 962243
    Elkies28.K28Z028.datum289.translatedRoot Elkies28.K28Z028.datum290.translatedRoot Elkies28.K28Z028.datum291.translatedRoot
    Elkies28.K28Z028.datum289.exponent Elkies28.K28Z028.datum290.exponent Elkies28.K28Z028.datum291.exponent
    Elkies28.K28Z028.datum289.root Elkies28.K28Z028.datum290.root Elkies28.K28Z028.datum291.root
    75706 75707 75708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum289 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum289 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum289 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum290 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum290 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum290 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum291 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum291 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum291 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146278) =
      [(75706, 2), (75707, 2), (75708, 2)])

/-- Fully split scalar CSR row 146279, above 962303. -/
theorem row_146279 : ordinaryPi (FullData.A.row (146279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962303) := ⟨Elkies28.K28Z028.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146279 : Fin 149155) 962303
    Elkies28.K28Z028.datum292.translatedRoot Elkies28.K28Z028.datum293.translatedRoot Elkies28.K28Z028.datum294.translatedRoot
    Elkies28.K28Z028.datum292.exponent Elkies28.K28Z028.datum293.exponent Elkies28.K28Z028.datum294.exponent
    Elkies28.K28Z028.datum292.root Elkies28.K28Z028.datum293.root Elkies28.K28Z028.datum294.root
    75709 75710 75711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum292 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum292 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum292 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum293 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum293 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum293 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum294 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum294 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum294 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146279) =
      [(75709, 2), (75710, 2), (75711, 2)])

/-- Fully split scalar CSR row 146280, above 962447. -/
theorem row_146280 : ordinaryPi (FullData.A.row (146280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962447) := ⟨Elkies28.K28Z028.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146280 : Fin 149155) 962447
    Elkies28.K28Z028.datum299.translatedRoot Elkies28.K28Z028.datum300.translatedRoot Elkies28.K28Z028.datum301.translatedRoot
    Elkies28.K28Z028.datum299.exponent Elkies28.K28Z028.datum300.exponent Elkies28.K28Z028.datum301.exponent
    Elkies28.K28Z028.datum299.root Elkies28.K28Z028.datum300.root Elkies28.K28Z028.datum301.root
    75716 75717 75718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum299 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum299 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum299 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum300 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum300 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum300 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum301 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum301 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum301 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146280) =
      [(75716, 2), (75717, 2), (75718, 2)])

/-- Fully split scalar CSR row 146281, above 962471. -/
theorem row_146281 : ordinaryPi (FullData.A.row (146281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962471) := ⟨Elkies28.K28Z028.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146281 : Fin 149155) 962471
    Elkies28.K28Z028.datum302.translatedRoot Elkies28.K28Z028.datum303.translatedRoot Elkies28.K28Z028.datum304.translatedRoot
    Elkies28.K28Z028.datum302.exponent Elkies28.K28Z028.datum303.exponent Elkies28.K28Z028.datum304.exponent
    Elkies28.K28Z028.datum302.root Elkies28.K28Z028.datum303.root Elkies28.K28Z028.datum304.root
    75719 75720 75721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum302 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum302 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum302 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum303 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum303 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum303 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum304 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum304 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum304 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146281) =
      [(75719, 2), (75720, 2), (75721, 2)])

/-- Fully split scalar CSR row 146282, above 962617. -/
theorem row_146282 : ordinaryPi (FullData.A.row (146282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962617) := ⟨Elkies28.K28Z028.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146282 : Fin 149155) 962617
    Elkies28.K28Z028.datum312.translatedRoot Elkies28.K28Z028.datum313.translatedRoot Elkies28.K28Z028.datum314.translatedRoot
    Elkies28.K28Z028.datum312.exponent Elkies28.K28Z028.datum313.exponent Elkies28.K28Z028.datum314.exponent
    Elkies28.K28Z028.datum312.root Elkies28.K28Z028.datum313.root Elkies28.K28Z028.datum314.root
    75729 75730 75731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum312 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum312 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum312 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum313 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum313 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum313 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum314 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum314 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum314 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146282) =
      [(75729, 2), (75730, 2), (75731, 2)])

/-- Fully split scalar CSR row 146283, above 962623. -/
theorem row_146283 : ordinaryPi (FullData.A.row (146283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962623) := ⟨Elkies28.K28Z028.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146283 : Fin 149155) 962623
    Elkies28.K28Z028.datum315.translatedRoot Elkies28.K28Z028.datum316.translatedRoot Elkies28.K28Z028.datum317.translatedRoot
    Elkies28.K28Z028.datum315.exponent Elkies28.K28Z028.datum316.exponent Elkies28.K28Z028.datum317.exponent
    Elkies28.K28Z028.datum315.root Elkies28.K28Z028.datum316.root Elkies28.K28Z028.datum317.root
    75732 75733 75734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum315 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum315 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum315 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum316 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum316 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum316 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum317 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum317 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum317 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146283) =
      [(75732, 2), (75733, 2), (75734, 2)])

/-- Fully split scalar CSR row 146284, above 962627. -/
theorem row_146284 : ordinaryPi (FullData.A.row (146284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962627) := ⟨Elkies28.K28Z028.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146284 : Fin 149155) 962627
    Elkies28.K28Z028.datum318.translatedRoot Elkies28.K28Z028.datum319.translatedRoot Elkies28.K28Z028.datum320.translatedRoot
    Elkies28.K28Z028.datum318.exponent Elkies28.K28Z028.datum319.exponent Elkies28.K28Z028.datum320.exponent
    Elkies28.K28Z028.datum318.root Elkies28.K28Z028.datum319.root Elkies28.K28Z028.datum320.root
    75735 75736 75737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum318 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum318 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum318 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum319 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum319 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum319 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum320 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum320 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum320 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146284) =
      [(75735, 2), (75736, 2), (75737, 2)])

/-- Fully split scalar CSR row 146285, above 962653. -/
theorem row_146285 : ordinaryPi (FullData.A.row (146285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962653) := ⟨Elkies28.K28Z028.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146285 : Fin 149155) 962653
    Elkies28.K28Z028.datum321.translatedRoot Elkies28.K28Z028.datum322.translatedRoot Elkies28.K28Z028.datum323.translatedRoot
    Elkies28.K28Z028.datum321.exponent Elkies28.K28Z028.datum322.exponent Elkies28.K28Z028.datum323.exponent
    Elkies28.K28Z028.datum321.root Elkies28.K28Z028.datum322.root Elkies28.K28Z028.datum323.root
    75738 75739 75740
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum321 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum321 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum321 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum322 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum322 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum322 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum323 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum323 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum323 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75740, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146285) =
      [(75738, 2), (75739, 2), (75740, 2)])

/-- Fully split scalar CSR row 146286, above 962737. -/
theorem row_146286 : ordinaryPi (FullData.A.row (146286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962737) := ⟨Elkies28.K28Z028.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146286 : Fin 149155) 962737
    Elkies28.K28Z028.datum327.translatedRoot Elkies28.K28Z028.datum328.translatedRoot Elkies28.K28Z028.datum329.translatedRoot
    Elkies28.K28Z028.datum327.exponent Elkies28.K28Z028.datum328.exponent Elkies28.K28Z028.datum329.exponent
    Elkies28.K28Z028.datum327.root Elkies28.K28Z028.datum328.root Elkies28.K28Z028.datum329.root
    75744 75745 75746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum327 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum327 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum327 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum328 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum328 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum328 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum329 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum329 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum329 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146286) =
      [(75744, 2), (75745, 2), (75746, 2)])

/-- Fully split scalar CSR row 146287, above 962783. -/
theorem row_146287 : ordinaryPi (FullData.A.row (146287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962783) := ⟨Elkies28.K28Z028.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146287 : Fin 149155) 962783
    Elkies28.K28Z028.datum332.translatedRoot Elkies28.K28Z028.datum333.translatedRoot Elkies28.K28Z028.datum334.translatedRoot
    Elkies28.K28Z028.datum332.exponent Elkies28.K28Z028.datum333.exponent Elkies28.K28Z028.datum334.exponent
    Elkies28.K28Z028.datum332.root Elkies28.K28Z028.datum333.root Elkies28.K28Z028.datum334.root
    75749 75750 75751
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum332 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum332 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum332 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum333 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum333 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum333 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum334 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum334 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum334 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75751, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146287) =
      [(75749, 2), (75750, 2), (75751, 2)])

/-- Fully split scalar CSR row 146288, above 962867. -/
theorem row_146288 : ordinaryPi (FullData.A.row (146288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962867) := ⟨Elkies28.K28Z028.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146288 : Fin 149155) 962867
    Elkies28.K28Z028.datum339.translatedRoot Elkies28.K28Z028.datum340.translatedRoot Elkies28.K28Z028.datum341.translatedRoot
    Elkies28.K28Z028.datum339.exponent Elkies28.K28Z028.datum340.exponent Elkies28.K28Z028.datum341.exponent
    Elkies28.K28Z028.datum339.root Elkies28.K28Z028.datum340.root Elkies28.K28Z028.datum341.root
    75756 75757 75758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum339 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum339 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum339 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum340 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum340 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum340 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum341 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum341 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum341 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146288) =
      [(75756, 2), (75757, 2), (75758, 2)])

/-- Fully split scalar CSR row 146289, above 962971. -/
theorem row_146289 : ordinaryPi (FullData.A.row (146289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 962971) := ⟨Elkies28.K28Z028.datum345.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146289 : Fin 149155) 962971
    Elkies28.K28Z028.datum345.translatedRoot Elkies28.K28Z028.datum346.translatedRoot Elkies28.K28Z028.datum347.translatedRoot
    Elkies28.K28Z028.datum345.exponent Elkies28.K28Z028.datum346.exponent Elkies28.K28Z028.datum347.exponent
    Elkies28.K28Z028.datum345.root Elkies28.K28Z028.datum346.root Elkies28.K28Z028.datum347.root
    75762 75763 75764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum345 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum345 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum345 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum346 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum346 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum346 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum347 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum347 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum347 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146289) =
      [(75762, 2), (75763, 2), (75764, 2)])

/-- Fully split scalar CSR row 146290, above 963173. -/
theorem row_146290 : ordinaryPi (FullData.A.row (146290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 963173) := ⟨Elkies28.K28Z028.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146290 : Fin 149155) 963173
    Elkies28.K28Z028.datum355.translatedRoot Elkies28.K28Z028.datum356.translatedRoot Elkies28.K28Z028.datum357.translatedRoot
    Elkies28.K28Z028.datum355.exponent Elkies28.K28Z028.datum356.exponent Elkies28.K28Z028.datum357.exponent
    Elkies28.K28Z028.datum355.root Elkies28.K28Z028.datum356.root Elkies28.K28Z028.datum357.root
    75772 75773 75774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum355 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum355 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum355 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum356 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum356 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum356 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum357 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum357 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum357 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146290) =
      [(75772, 2), (75773, 2), (75774, 2)])

/-- Fully split scalar CSR row 146291, above 963187. -/
theorem row_146291 : ordinaryPi (FullData.A.row (146291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 963187) := ⟨Elkies28.K28Z028.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146291 : Fin 149155) 963187
    Elkies28.K28Z028.datum359.translatedRoot Elkies28.K28Z028.datum360.translatedRoot Elkies28.K28Z028.datum361.translatedRoot
    Elkies28.K28Z028.datum359.exponent Elkies28.K28Z028.datum360.exponent Elkies28.K28Z028.datum361.exponent
    Elkies28.K28Z028.datum359.root Elkies28.K28Z028.datum360.root Elkies28.K28Z028.datum361.root
    75776 75777 75778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum359 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum359 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum359 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum360 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum360 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum360 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum361 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum361 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum361 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146291) =
      [(75776, 2), (75777, 2), (75778, 2)])

/-- Fully split scalar CSR row 146292, above 963227. -/
theorem row_146292 : ordinaryPi (FullData.A.row (146292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 963227) := ⟨Elkies28.K28Z028.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146292 : Fin 149155) 963227
    Elkies28.K28Z028.datum364.translatedRoot Elkies28.K28Z028.datum365.translatedRoot Elkies28.K28Z028.datum366.translatedRoot
    Elkies28.K28Z028.datum364.exponent Elkies28.K28Z028.datum365.exponent Elkies28.K28Z028.datum366.exponent
    Elkies28.K28Z028.datum364.root Elkies28.K28Z028.datum365.root Elkies28.K28Z028.datum366.root
    75781 75782 75783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum364 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum364 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum364 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum365 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum365 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum365 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum366 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum366 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum366 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146292) =
      [(75781, 2), (75782, 2), (75783, 2)])

/-- Fully split scalar CSR row 146293, above 963239. -/
theorem row_146293 : ordinaryPi (FullData.A.row (146293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 963239) := ⟨Elkies28.K28Z028.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146293 : Fin 149155) 963239
    Elkies28.K28Z028.datum367.translatedRoot Elkies28.K28Z028.datum368.translatedRoot Elkies28.K28Z028.datum369.translatedRoot
    Elkies28.K28Z028.datum367.exponent Elkies28.K28Z028.datum368.exponent Elkies28.K28Z028.datum369.exponent
    Elkies28.K28Z028.datum367.root Elkies28.K28Z028.datum368.root Elkies28.K28Z028.datum369.root
    75784 75785 75786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum367 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum367 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum367 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum368 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum368 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum368 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum369 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum369 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum369 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146293) =
      [(75784, 2), (75785, 2), (75786, 2)])

/-- Fully split scalar CSR row 146294, above 963397. -/
theorem row_146294 : ordinaryPi (FullData.A.row (146294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 963397) := ⟨Elkies28.K28Z028.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146294 : Fin 149155) 963397
    Elkies28.K28Z028.datum380.translatedRoot Elkies28.K28Z028.datum381.translatedRoot Elkies28.K28Z028.datum382.translatedRoot
    Elkies28.K28Z028.datum380.exponent Elkies28.K28Z028.datum381.exponent Elkies28.K28Z028.datum382.exponent
    Elkies28.K28Z028.datum380.root Elkies28.K28Z028.datum381.root Elkies28.K28Z028.datum382.root
    75797 75798 75799
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum380 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum380 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum380 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum381 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum381 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum381 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum382 ∈ Elkies28.K28C378.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum382 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum382 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75799, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146294) =
      [(75797, 2), (75798, 2), (75799, 2)])

/-- Fully split scalar CSR row 146295, above 963419. -/
theorem row_146295 : ordinaryPi (FullData.A.row (146295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 963419) := ⟨Elkies28.K28Z028.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146295 : Fin 149155) 963419
    Elkies28.K28Z028.datum383.translatedRoot Elkies28.K28Z028.datum384.translatedRoot Elkies28.K28Z028.datum385.translatedRoot
    Elkies28.K28Z028.datum383.exponent Elkies28.K28Z028.datum384.exponent Elkies28.K28Z028.datum385.exponent
    Elkies28.K28Z028.datum383.root Elkies28.K28Z028.datum384.root Elkies28.K28Z028.datum385.root
    75800 75801 75802
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum383 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum383 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum383 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum384 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum384 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum384 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum385 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum385 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum385 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75802, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146295) =
      [(75800, 2), (75801, 2), (75802, 2)])

/-- Fully split scalar CSR row 146296, above 963667. -/
theorem row_146296 : ordinaryPi (FullData.A.row (146296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 963667) := ⟨Elkies28.K28Z028.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146296 : Fin 149155) 963667
    Elkies28.K28Z028.datum396.translatedRoot Elkies28.K28Z028.datum397.translatedRoot Elkies28.K28Z028.datum398.translatedRoot
    Elkies28.K28Z028.datum396.exponent Elkies28.K28Z028.datum397.exponent Elkies28.K28Z028.datum398.exponent
    Elkies28.K28Z028.datum396.root Elkies28.K28Z028.datum397.root Elkies28.K28Z028.datum398.root
    75813 75814 75815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum396 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum396 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum396 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum397 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum397 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum397 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum398 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum398 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum398 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146296) =
      [(75813, 2), (75814, 2), (75815, 2)])

/-- Fully split scalar CSR row 146297, above 963691. -/
theorem row_146297 : ordinaryPi (FullData.A.row (146297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 963691) := ⟨Elkies28.K28Z028.datum400.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146297 : Fin 149155) 963691
    Elkies28.K28Z028.datum400.translatedRoot Elkies28.K28Z028.datum401.translatedRoot Elkies28.K28Z028.datum402.translatedRoot
    Elkies28.K28Z028.datum400.exponent Elkies28.K28Z028.datum401.exponent Elkies28.K28Z028.datum402.exponent
    Elkies28.K28Z028.datum400.root Elkies28.K28Z028.datum401.root Elkies28.K28Z028.datum402.root
    75817 75818 75819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum400 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum400 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum400 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum401 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum401 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum401 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum402 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum402 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum402 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146297) =
      [(75817, 2), (75818, 2), (75819, 2)])

/-- Fully split scalar CSR row 146298, above 963799. -/
theorem row_146298 : ordinaryPi (FullData.A.row (146298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 963799) := ⟨Elkies28.K28Z028.datum409.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146298 : Fin 149155) 963799
    Elkies28.K28Z028.datum409.translatedRoot Elkies28.K28Z028.datum410.translatedRoot Elkies28.K28Z028.datum411.translatedRoot
    Elkies28.K28Z028.datum409.exponent Elkies28.K28Z028.datum410.exponent Elkies28.K28Z028.datum411.exponent
    Elkies28.K28Z028.datum409.root Elkies28.K28Z028.datum410.root Elkies28.K28Z028.datum411.root
    75826 75827 75828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum409 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum409 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum409 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum410 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum410 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum410 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum411 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum411 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum411 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146298) =
      [(75826, 2), (75827, 2), (75828, 2)])

/-- Fully split scalar CSR row 146299, above 963973. -/
theorem row_146299 : ordinaryPi (FullData.A.row (146299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 963973) := ⟨Elkies28.K28Z028.datum418.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146299 : Fin 149155) 963973
    Elkies28.K28Z028.datum418.translatedRoot Elkies28.K28Z028.datum419.translatedRoot Elkies28.K28Z028.datum420.translatedRoot
    Elkies28.K28Z028.datum418.exponent Elkies28.K28Z028.datum419.exponent Elkies28.K28Z028.datum420.exponent
    Elkies28.K28Z028.datum418.root Elkies28.K28Z028.datum419.root Elkies28.K28Z028.datum420.root
    75835 75836 75837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum418 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum418 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum418 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum419 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum419 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum419 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum420 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum420 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum420 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146299) =
      [(75835, 2), (75836, 2), (75837, 2)])

/-- Fully split scalar CSR row 146300, above 964027. -/
theorem row_146300 : ordinaryPi (FullData.A.row (146300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 964027) := ⟨Elkies28.K28Z028.datum421.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146300 : Fin 149155) 964027
    Elkies28.K28Z028.datum421.translatedRoot Elkies28.K28Z028.datum422.translatedRoot Elkies28.K28Z028.datum423.translatedRoot
    Elkies28.K28Z028.datum421.exponent Elkies28.K28Z028.datum422.exponent Elkies28.K28Z028.datum423.exponent
    Elkies28.K28Z028.datum421.root Elkies28.K28Z028.datum422.root Elkies28.K28Z028.datum423.root
    75838 75839 75840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum421 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum421 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum421 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum422 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum422 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum422 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum423 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum423 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum423 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146300) =
      [(75838, 2), (75839, 2), (75840, 2)])

/-- Fully split scalar CSR row 146301, above 964133. -/
theorem row_146301 : ordinaryPi (FullData.A.row (146301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 964133) := ⟨Elkies28.K28Z028.datum427.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146301 : Fin 149155) 964133
    Elkies28.K28Z028.datum427.translatedRoot Elkies28.K28Z028.datum428.translatedRoot Elkies28.K28Z028.datum429.translatedRoot
    Elkies28.K28Z028.datum427.exponent Elkies28.K28Z028.datum428.exponent Elkies28.K28Z028.datum429.exponent
    Elkies28.K28Z028.datum427.root Elkies28.K28Z028.datum428.root Elkies28.K28Z028.datum429.root
    75844 75845 75846
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum427 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum427 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum427 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum428 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum428 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum428 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum429 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum429 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum429 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75846, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146301) =
      [(75844, 2), (75845, 2), (75846, 2)])

/-- Fully split scalar CSR row 146302, above 964339. -/
theorem row_146302 : ordinaryPi (FullData.A.row (146302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 964339) := ⟨Elkies28.K28Z028.datum437.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146302 : Fin 149155) 964339
    Elkies28.K28Z028.datum437.translatedRoot Elkies28.K28Z028.datum438.translatedRoot Elkies28.K28Z028.datum439.translatedRoot
    Elkies28.K28Z028.datum437.exponent Elkies28.K28Z028.datum438.exponent Elkies28.K28Z028.datum439.exponent
    Elkies28.K28Z028.datum437.root Elkies28.K28Z028.datum438.root Elkies28.K28Z028.datum439.root
    75854 75855 75856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum437 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum437 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum437 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum438 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum438 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum438 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum439 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum439 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum439 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146302) =
      [(75854, 2), (75855, 2), (75856, 2)])

/-- Fully split scalar CSR row 146303, above 964351. -/
theorem row_146303 : ordinaryPi (FullData.A.row (146303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 964351) := ⟨Elkies28.K28Z028.datum440.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146303 : Fin 149155) 964351
    Elkies28.K28Z028.datum440.translatedRoot Elkies28.K28Z028.datum441.translatedRoot Elkies28.K28Z028.datum442.translatedRoot
    Elkies28.K28Z028.datum440.exponent Elkies28.K28Z028.datum441.exponent Elkies28.K28Z028.datum442.exponent
    Elkies28.K28Z028.datum440.root Elkies28.K28Z028.datum441.root Elkies28.K28Z028.datum442.root
    75857 75858 75859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum440 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum440 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum440 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum441 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum441 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum441 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum442 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum442 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum442 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146303) =
      [(75857, 2), (75858, 2), (75859, 2)])

/-- Fully split scalar CSR row 146304, above 964357. -/
theorem row_146304 : ordinaryPi (FullData.A.row (146304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 964357) := ⟨Elkies28.K28Z028.datum443.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146304 : Fin 149155) 964357
    Elkies28.K28Z028.datum443.translatedRoot Elkies28.K28Z028.datum444.translatedRoot Elkies28.K28Z028.datum445.translatedRoot
    Elkies28.K28Z028.datum443.exponent Elkies28.K28Z028.datum444.exponent Elkies28.K28Z028.datum445.exponent
    Elkies28.K28Z028.datum443.root Elkies28.K28Z028.datum444.root Elkies28.K28Z028.datum445.root
    75860 75861 75862
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum443 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum443 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum443 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum444 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum444 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum444 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum445 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum445 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum445 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75862, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146304) =
      [(75860, 2), (75861, 2), (75862, 2)])

/-- Fully split scalar CSR row 146305, above 964373. -/
theorem row_146305 : ordinaryPi (FullData.A.row (146305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 964373) := ⟨Elkies28.K28Z028.datum446.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146305 : Fin 149155) 964373
    Elkies28.K28Z028.datum446.translatedRoot Elkies28.K28Z028.datum447.translatedRoot Elkies28.K28Z028.datum448.translatedRoot
    Elkies28.K28Z028.datum446.exponent Elkies28.K28Z028.datum447.exponent Elkies28.K28Z028.datum448.exponent
    Elkies28.K28Z028.datum446.root Elkies28.K28Z028.datum447.root Elkies28.K28Z028.datum448.root
    75863 75864 75865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum446 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum446 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum446 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum447 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum447 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum447 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum448 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum448 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum448 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146305) =
      [(75863, 2), (75864, 2), (75865, 2)])

/-- Fully split scalar CSR row 146306, above 964507. -/
theorem row_146306 : ordinaryPi (FullData.A.row (146306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 964507) := ⟨Elkies28.K28Z028.datum452.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146306 : Fin 149155) 964507
    Elkies28.K28Z028.datum452.translatedRoot Elkies28.K28Z028.datum453.translatedRoot Elkies28.K28Z028.datum454.translatedRoot
    Elkies28.K28Z028.datum452.exponent Elkies28.K28Z028.datum453.exponent Elkies28.K28Z028.datum454.exponent
    Elkies28.K28Z028.datum452.root Elkies28.K28Z028.datum453.root Elkies28.K28Z028.datum454.root
    75869 75870 75871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum452 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum452 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum452 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum453 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum453 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum453 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum454 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum454 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum454 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146306) =
      [(75869, 2), (75870, 2), (75871, 2)])

/-- Fully split scalar CSR row 146307, above 964577. -/
theorem row_146307 : ordinaryPi (FullData.A.row (146307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 964577) := ⟨Elkies28.K28Z028.datum460.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146307 : Fin 149155) 964577
    Elkies28.K28Z028.datum460.translatedRoot Elkies28.K28Z028.datum461.translatedRoot Elkies28.K28Z028.datum462.translatedRoot
    Elkies28.K28Z028.datum460.exponent Elkies28.K28Z028.datum461.exponent Elkies28.K28Z028.datum462.exponent
    Elkies28.K28Z028.datum460.root Elkies28.K28Z028.datum461.root Elkies28.K28Z028.datum462.root
    75877 75878 75879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum460 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum460 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum460 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum461 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum461 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum461 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum462 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum462 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum462 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146307) =
      [(75877, 2), (75878, 2), (75879, 2)])

/-- Fully split scalar CSR row 146308, above 964823. -/
theorem row_146308 : ordinaryPi (FullData.A.row (146308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 964823) := ⟨Elkies28.K28Z028.datum474.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146308 : Fin 149155) 964823
    Elkies28.K28Z028.datum474.translatedRoot Elkies28.K28Z028.datum475.translatedRoot Elkies28.K28Z028.datum476.translatedRoot
    Elkies28.K28Z028.datum474.exponent Elkies28.K28Z028.datum475.exponent Elkies28.K28Z028.datum476.exponent
    Elkies28.K28Z028.datum474.root Elkies28.K28Z028.datum475.root Elkies28.K28Z028.datum476.root
    75891 75892 75893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum474 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum474 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum474 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum475 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum475 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum475 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum476 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum476 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum476 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146308) =
      [(75891, 2), (75892, 2), (75893, 2)])

/-- Fully split scalar CSR row 146309, above 964829. -/
theorem row_146309 : ordinaryPi (FullData.A.row (146309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 964829) := ⟨Elkies28.K28Z028.datum477.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146309 : Fin 149155) 964829
    Elkies28.K28Z028.datum477.translatedRoot Elkies28.K28Z028.datum478.translatedRoot Elkies28.K28Z028.datum479.translatedRoot
    Elkies28.K28Z028.datum477.exponent Elkies28.K28Z028.datum478.exponent Elkies28.K28Z028.datum479.exponent
    Elkies28.K28Z028.datum477.root Elkies28.K28Z028.datum478.root Elkies28.K28Z028.datum479.root
    75894 75895 75896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum477 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum477 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum477 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum478 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum478 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum478 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum479 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum479 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum479 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146309) =
      [(75894, 2), (75895, 2), (75896, 2)])

/-- Fully split scalar CSR row 146310, above 964861. -/
theorem row_146310 : ordinaryPi (FullData.A.row (146310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 964861) := ⟨Elkies28.K28Z028.datum480.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146310 : Fin 149155) 964861
    Elkies28.K28Z028.datum480.translatedRoot Elkies28.K28Z028.datum481.translatedRoot Elkies28.K28Z028.datum482.translatedRoot
    Elkies28.K28Z028.datum480.exponent Elkies28.K28Z028.datum481.exponent Elkies28.K28Z028.datum482.exponent
    Elkies28.K28Z028.datum480.root Elkies28.K28Z028.datum481.root Elkies28.K28Z028.datum482.root
    75897 75898 75899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum480 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum480 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum480 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum481 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum481 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum481 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum482 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum482 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum482 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146310) =
      [(75897, 2), (75898, 2), (75899, 2)])

/-- Fully split scalar CSR row 146311, above 964897. -/
theorem row_146311 : ordinaryPi (FullData.A.row (146311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 964897) := ⟨Elkies28.K28Z028.datum486.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146311 : Fin 149155) 964897
    Elkies28.K28Z028.datum486.translatedRoot Elkies28.K28Z028.datum487.translatedRoot Elkies28.K28Z028.datum488.translatedRoot
    Elkies28.K28Z028.datum486.exponent Elkies28.K28Z028.datum487.exponent Elkies28.K28Z028.datum488.exponent
    Elkies28.K28Z028.datum486.root Elkies28.K28Z028.datum487.root Elkies28.K28Z028.datum488.root
    75903 75904 75905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum486 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum486 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum486 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum487 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum487 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum487 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum488 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum488 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum488 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146311) =
      [(75903, 2), (75904, 2), (75905, 2)])

/-- Fully split scalar CSR row 146312, above 965023. -/
theorem row_146312 : ordinaryPi (FullData.A.row (146312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965023) := ⟨Elkies28.K28Z028.datum492.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146312 : Fin 149155) 965023
    Elkies28.K28Z028.datum492.translatedRoot Elkies28.K28Z028.datum493.translatedRoot Elkies28.K28Z028.datum494.translatedRoot
    Elkies28.K28Z028.datum492.exponent Elkies28.K28Z028.datum493.exponent Elkies28.K28Z028.datum494.exponent
    Elkies28.K28Z028.datum492.root Elkies28.K28Z028.datum493.root Elkies28.K28Z028.datum494.root
    75909 75910 75911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum492 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum492 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum492 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum493 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum493 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum493 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum494 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum494 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum494 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146312) =
      [(75909, 2), (75910, 2), (75911, 2)])

/-- Fully split scalar CSR row 146313, above 965113. -/
theorem row_146313 : ordinaryPi (FullData.A.row (146313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965113) := ⟨Elkies28.K28Z028.datum497.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146313 : Fin 149155) 965113
    Elkies28.K28Z028.datum497.translatedRoot Elkies28.K28Z028.datum498.translatedRoot Elkies28.K28Z028.datum499.translatedRoot
    Elkies28.K28Z028.datum497.exponent Elkies28.K28Z028.datum498.exponent Elkies28.K28Z028.datum499.exponent
    Elkies28.K28Z028.datum497.root Elkies28.K28Z028.datum498.root Elkies28.K28Z028.datum499.root
    75914 75915 75916
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum497 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum497 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum497 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum498 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum498 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum498 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum499 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum499 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum499 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75916, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146313) =
      [(75914, 2), (75915, 2), (75916, 2)])

/-- Fully split scalar CSR row 146314, above 965117. -/
theorem row_146314 : ordinaryPi (FullData.A.row (146314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965117) := ⟨Elkies28.K28Z028.datum500.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146314 : Fin 149155) 965117
    Elkies28.K28Z028.datum500.translatedRoot Elkies28.K28Z028.datum501.translatedRoot Elkies28.K28Z028.datum502.translatedRoot
    Elkies28.K28Z028.datum500.exponent Elkies28.K28Z028.datum501.exponent Elkies28.K28Z028.datum502.exponent
    Elkies28.K28Z028.datum500.root Elkies28.K28Z028.datum501.root Elkies28.K28Z028.datum502.root
    75917 75918 75919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum500 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum500 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum500 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum501 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum501 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum501 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum502 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum502 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum502 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146314) =
      [(75917, 2), (75918, 2), (75919, 2)])

/-- Fully split scalar CSR row 146315, above 965131. -/
theorem row_146315 : ordinaryPi (FullData.A.row (146315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965131) := ⟨Elkies28.K28Z028.datum503.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146315 : Fin 149155) 965131
    Elkies28.K28Z028.datum503.translatedRoot Elkies28.K28Z028.datum504.translatedRoot Elkies28.K28Z028.datum505.translatedRoot
    Elkies28.K28Z028.datum503.exponent Elkies28.K28Z028.datum504.exponent Elkies28.K28Z028.datum505.exponent
    Elkies28.K28Z028.datum503.root Elkies28.K28Z028.datum504.root Elkies28.K28Z028.datum505.root
    75920 75921 75922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum503 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum503 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum503 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum504 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum504 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum504 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum505 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum505 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum505 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146315) =
      [(75920, 2), (75921, 2), (75922, 2)])

/-- Fully split scalar CSR row 146316, above 965197. -/
theorem row_146316 : ordinaryPi (FullData.A.row (146316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965197) := ⟨Elkies28.K28Z028.datum509.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146316 : Fin 149155) 965197
    Elkies28.K28Z028.datum509.translatedRoot Elkies28.K28Z028.datum510.translatedRoot Elkies28.K28Z028.datum511.translatedRoot
    Elkies28.K28Z028.datum509.exponent Elkies28.K28Z028.datum510.exponent Elkies28.K28Z028.datum511.exponent
    Elkies28.K28Z028.datum509.root Elkies28.K28Z028.datum510.root Elkies28.K28Z028.datum511.root
    75926 75927 75928
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum509 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum509 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum509 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum510 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum510 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum510 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum511 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum511 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum511 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75928, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146316) =
      [(75926, 2), (75927, 2), (75928, 2)])

/-- Fully split scalar CSR row 146317, above 965303. -/
theorem row_146317 : ordinaryPi (FullData.A.row (146317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965303) := ⟨Elkies28.K28Z028.datum515.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146317 : Fin 149155) 965303
    Elkies28.K28Z028.datum515.translatedRoot Elkies28.K28Z028.datum516.translatedRoot Elkies28.K28Z028.datum517.translatedRoot
    Elkies28.K28Z028.datum515.exponent Elkies28.K28Z028.datum516.exponent Elkies28.K28Z028.datum517.exponent
    Elkies28.K28Z028.datum515.root Elkies28.K28Z028.datum516.root Elkies28.K28Z028.datum517.root
    75932 75933 75934
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum515 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum515 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum515 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum516 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum516 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum516 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum517 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum517 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum517 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75934, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146317) =
      [(75932, 2), (75933, 2), (75934, 2)])

/-- Fully split scalar CSR row 146318, above 965357. -/
theorem row_146318 : ordinaryPi (FullData.A.row (146318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965357) := ⟨Elkies28.K28Z028.datum519.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146318 : Fin 149155) 965357
    Elkies28.K28Z028.datum519.translatedRoot Elkies28.K28Z028.datum520.translatedRoot Elkies28.K28Z028.datum521.translatedRoot
    Elkies28.K28Z028.datum519.exponent Elkies28.K28Z028.datum520.exponent Elkies28.K28Z028.datum521.exponent
    Elkies28.K28Z028.datum519.root Elkies28.K28Z028.datum520.root Elkies28.K28Z028.datum521.root
    75936 75937 75938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum519 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum519 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum519 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum520 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum520 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum520 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum521 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum521 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum521 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146318) =
      [(75936, 2), (75937, 2), (75938, 2)])

/-- Fully split scalar CSR row 146319, above 965407. -/
theorem row_146319 : ordinaryPi (FullData.A.row (146319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965407) := ⟨Elkies28.K28Z028.datum523.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146319 : Fin 149155) 965407
    Elkies28.K28Z028.datum523.translatedRoot Elkies28.K28Z028.datum524.translatedRoot Elkies28.K28Z028.datum525.translatedRoot
    Elkies28.K28Z028.datum523.exponent Elkies28.K28Z028.datum524.exponent Elkies28.K28Z028.datum525.exponent
    Elkies28.K28Z028.datum523.root Elkies28.K28Z028.datum524.root Elkies28.K28Z028.datum525.root
    75940 75941 75942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum523 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum523 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum523 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum524 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum524 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum524 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum525 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum525 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum525 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146319) =
      [(75940, 2), (75941, 2), (75942, 2)])

/-- Fully split scalar CSR row 146320, above 965453. -/
theorem row_146320 : ordinaryPi (FullData.A.row (146320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965453) := ⟨Elkies28.K28Z028.datum529.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146320 : Fin 149155) 965453
    Elkies28.K28Z028.datum529.translatedRoot Elkies28.K28Z028.datum530.translatedRoot Elkies28.K28Z028.datum531.translatedRoot
    Elkies28.K28Z028.datum529.exponent Elkies28.K28Z028.datum530.exponent Elkies28.K28Z028.datum531.exponent
    Elkies28.K28Z028.datum529.root Elkies28.K28Z028.datum530.root Elkies28.K28Z028.datum531.root
    75946 75947 75948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum529 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum529 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum529 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum530 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum530 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum530 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum531 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum531 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum531 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146320) =
      [(75946, 2), (75947, 2), (75948, 2)])

/-- Fully split scalar CSR row 146321, above 965519. -/
theorem row_146321 : ordinaryPi (FullData.A.row (146321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965519) := ⟨Elkies28.K28Z028.datum534.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146321 : Fin 149155) 965519
    Elkies28.K28Z028.datum534.translatedRoot Elkies28.K28Z028.datum535.translatedRoot Elkies28.K28Z028.datum536.translatedRoot
    Elkies28.K28Z028.datum534.exponent Elkies28.K28Z028.datum535.exponent Elkies28.K28Z028.datum536.exponent
    Elkies28.K28Z028.datum534.root Elkies28.K28Z028.datum535.root Elkies28.K28Z028.datum536.root
    75951 75952 75953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum534 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum534 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum534 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum535 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum535 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum535 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum536 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum536 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum536 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146321) =
      [(75951, 2), (75952, 2), (75953, 2)])

/-- Fully split scalar CSR row 146322, above 965639. -/
theorem row_146322 : ordinaryPi (FullData.A.row (146322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965639) := ⟨Elkies28.K28Z028.datum541.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146322 : Fin 149155) 965639
    Elkies28.K28Z028.datum541.translatedRoot Elkies28.K28Z028.datum542.translatedRoot Elkies28.K28Z028.datum543.translatedRoot
    Elkies28.K28Z028.datum541.exponent Elkies28.K28Z028.datum542.exponent Elkies28.K28Z028.datum543.exponent
    Elkies28.K28Z028.datum541.root Elkies28.K28Z028.datum542.root Elkies28.K28Z028.datum543.root
    75958 75959 75960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum541 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum541 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum541 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum542 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum542 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum542 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum543 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum543 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum543 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146322) =
      [(75958, 2), (75959, 2), (75960, 2)])

/-- Fully split scalar CSR row 146323, above 965677. -/
theorem row_146323 : ordinaryPi (FullData.A.row (146323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965677) := ⟨Elkies28.K28Z028.datum544.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146323 : Fin 149155) 965677
    Elkies28.K28Z028.datum544.translatedRoot Elkies28.K28Z028.datum545.translatedRoot Elkies28.K28Z028.datum546.translatedRoot
    Elkies28.K28Z028.datum544.exponent Elkies28.K28Z028.datum545.exponent Elkies28.K28Z028.datum546.exponent
    Elkies28.K28Z028.datum544.root Elkies28.K28Z028.datum545.root Elkies28.K28Z028.datum546.root
    75961 75962 75963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum544 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum544 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum544 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum545 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum545 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum545 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum546 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum546 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum546 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146323) =
      [(75961, 2), (75962, 2), (75963, 2)])

/-- Fully split scalar CSR row 146324, above 965801. -/
theorem row_146324 : ordinaryPi (FullData.A.row (146324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965801) := ⟨Elkies28.K28Z028.datum549.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146324 : Fin 149155) 965801
    Elkies28.K28Z028.datum549.translatedRoot Elkies28.K28Z028.datum550.translatedRoot Elkies28.K28Z028.datum551.translatedRoot
    Elkies28.K28Z028.datum549.exponent Elkies28.K28Z028.datum550.exponent Elkies28.K28Z028.datum551.exponent
    Elkies28.K28Z028.datum549.root Elkies28.K28Z028.datum550.root Elkies28.K28Z028.datum551.root
    75966 75967 75968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum549 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum549 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum549 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum550 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum550 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum550 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum551 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum551 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum551 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146324) =
      [(75966, 2), (75967, 2), (75968, 2)])

/-- Fully split scalar CSR row 146325, above 965953. -/
theorem row_146325 : ordinaryPi (FullData.A.row (146325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 965953) := ⟨Elkies28.K28Z028.datum554.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146325 : Fin 149155) 965953
    Elkies28.K28Z028.datum554.translatedRoot Elkies28.K28Z028.datum555.translatedRoot Elkies28.K28Z028.datum556.translatedRoot
    Elkies28.K28Z028.datum554.exponent Elkies28.K28Z028.datum555.exponent Elkies28.K28Z028.datum556.exponent
    Elkies28.K28Z028.datum554.root Elkies28.K28Z028.datum555.root Elkies28.K28Z028.datum556.root
    75971 75972 75973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum554 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum554 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum554 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum555 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum555 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum555 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum556 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum556 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum556 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146325) =
      [(75971, 2), (75972, 2), (75973, 2)])

/-- Fully split scalar CSR row 146326, above 966013. -/
theorem row_146326 : ordinaryPi (FullData.A.row (146326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 966013) := ⟨Elkies28.K28Z028.datum559.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146326 : Fin 149155) 966013
    Elkies28.K28Z028.datum559.translatedRoot Elkies28.K28Z028.datum560.translatedRoot Elkies28.K28Z028.datum561.translatedRoot
    Elkies28.K28Z028.datum559.exponent Elkies28.K28Z028.datum560.exponent Elkies28.K28Z028.datum561.exponent
    Elkies28.K28Z028.datum559.root Elkies28.K28Z028.datum560.root Elkies28.K28Z028.datum561.root
    75976 75977 75978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum559 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum559 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum559 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum560 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum560 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum560 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum561 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum561 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum561 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146326) =
      [(75976, 2), (75977, 2), (75978, 2)])

/-- Fully split scalar CSR row 146327, above 966241. -/
theorem row_146327 : ordinaryPi (FullData.A.row (146327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 966241) := ⟨Elkies28.K28Z028.datum569.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146327 : Fin 149155) 966241
    Elkies28.K28Z028.datum569.translatedRoot Elkies28.K28Z028.datum570.translatedRoot Elkies28.K28Z028.datum571.translatedRoot
    Elkies28.K28Z028.datum569.exponent Elkies28.K28Z028.datum570.exponent Elkies28.K28Z028.datum571.exponent
    Elkies28.K28Z028.datum569.root Elkies28.K28Z028.datum570.root Elkies28.K28Z028.datum571.root
    75986 75987 75988
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum569 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum569 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum569 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum570 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum570 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum570 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum571 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum571 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum571 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75988, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146327) =
      [(75986, 2), (75987, 2), (75988, 2)])

/-- Fully split scalar CSR row 146328, above 966307. -/
theorem row_146328 : ordinaryPi (FullData.A.row (146328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 966307) := ⟨Elkies28.K28Z028.datum575.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146328 : Fin 149155) 966307
    Elkies28.K28Z028.datum575.translatedRoot Elkies28.K28Z028.datum576.translatedRoot Elkies28.K28Z028.datum577.translatedRoot
    Elkies28.K28Z028.datum575.exponent Elkies28.K28Z028.datum576.exponent Elkies28.K28Z028.datum577.exponent
    Elkies28.K28Z028.datum575.root Elkies28.K28Z028.datum576.root Elkies28.K28Z028.datum577.root
    75992 75993 75994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum575 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum575 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum575 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum576 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum576 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum576 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum577 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum577 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum577 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146328) =
      [(75992, 2), (75993, 2), (75994, 2)])

/-- Fully split scalar CSR row 146329, above 966337. -/
theorem row_146329 : ordinaryPi (FullData.A.row (146329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 966337) := ⟨Elkies28.K28Z028.datum580.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146329 : Fin 149155) 966337
    Elkies28.K28Z028.datum580.translatedRoot Elkies28.K28Z028.datum581.translatedRoot Elkies28.K28Z028.datum582.translatedRoot
    Elkies28.K28Z028.datum580.exponent Elkies28.K28Z028.datum581.exponent Elkies28.K28Z028.datum582.exponent
    Elkies28.K28Z028.datum580.root Elkies28.K28Z028.datum581.root Elkies28.K28Z028.datum582.root
    75997 75998 75999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum580 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum580 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum580 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum581 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum581 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum581 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum582 ∈ Elkies28.K28C379.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum582 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum582 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146329) =
      [(75997, 2), (75998, 2), (75999, 2)])

/-- Fully split scalar CSR row 146330, above 966377. -/
theorem row_146330 : ordinaryPi (FullData.A.row (146330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 966377) := ⟨Elkies28.K28Z028.datum584.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146330 : Fin 149155) 966377
    Elkies28.K28Z028.datum584.translatedRoot Elkies28.K28Z028.datum585.translatedRoot Elkies28.K28Z028.datum586.translatedRoot
    Elkies28.K28Z028.datum584.exponent Elkies28.K28Z028.datum585.exponent Elkies28.K28Z028.datum586.exponent
    Elkies28.K28Z028.datum584.root Elkies28.K28Z028.datum585.root Elkies28.K28Z028.datum586.root
    76001 76002 76003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum584 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum584 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum584 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum585 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum585 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum585 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum586 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum586 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum586 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146330) =
      [(76001, 2), (76002, 2), (76003, 2)])

/-- Fully split scalar CSR row 146331, above 966491. -/
theorem row_146331 : ordinaryPi (FullData.A.row (146331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 966491) := ⟨Elkies28.K28Z028.datum593.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146331 : Fin 149155) 966491
    Elkies28.K28Z028.datum593.translatedRoot Elkies28.K28Z028.datum594.translatedRoot Elkies28.K28Z028.datum595.translatedRoot
    Elkies28.K28Z028.datum593.exponent Elkies28.K28Z028.datum594.exponent Elkies28.K28Z028.datum595.exponent
    Elkies28.K28Z028.datum593.root Elkies28.K28Z028.datum594.root Elkies28.K28Z028.datum595.root
    76010 76011 76012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum593 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum593 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum593 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum594 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum594 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum594 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum595 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum595 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum595 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146331) =
      [(76010, 2), (76011, 2), (76012, 2)])

/-- Fully split scalar CSR row 146332, above 966527. -/
theorem row_146332 : ordinaryPi (FullData.A.row (146332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 966527) := ⟨Elkies28.K28Z028.datum597.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146332 : Fin 149155) 966527
    Elkies28.K28Z028.datum597.translatedRoot Elkies28.K28Z028.datum598.translatedRoot Elkies28.K28Z028.datum599.translatedRoot
    Elkies28.K28Z028.datum597.exponent Elkies28.K28Z028.datum598.exponent Elkies28.K28Z028.datum599.exponent
    Elkies28.K28Z028.datum597.root Elkies28.K28Z028.datum598.root Elkies28.K28Z028.datum599.root
    76014 76015 76016
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum597 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum597 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum597 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum598 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum598 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum598 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum599 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum599 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum599 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76016, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146332) =
      [(76014, 2), (76015, 2), (76016, 2)])

/-- Fully split scalar CSR row 146333, above 966727. -/
theorem row_146333 : ordinaryPi (FullData.A.row (146333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 966727) := ⟨Elkies28.K28Z028.datum607.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146333 : Fin 149155) 966727
    Elkies28.K28Z028.datum607.translatedRoot Elkies28.K28Z028.datum608.translatedRoot Elkies28.K28Z028.datum609.translatedRoot
    Elkies28.K28Z028.datum607.exponent Elkies28.K28Z028.datum608.exponent Elkies28.K28Z028.datum609.exponent
    Elkies28.K28Z028.datum607.root Elkies28.K28Z028.datum608.root Elkies28.K28Z028.datum609.root
    76024 76025 76026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum607 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum607 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum607 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum608 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum608 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum608 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum609 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum609 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum609 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146333) =
      [(76024, 2), (76025, 2), (76026, 2)])

/-- Fully split scalar CSR row 146334, above 966781. -/
theorem row_146334 : ordinaryPi (FullData.A.row (146334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 966781) := ⟨Elkies28.K28Z028.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146334 : Fin 149155) 966781
    Elkies28.K28Z028.datum610.translatedRoot Elkies28.K28Z028.datum611.translatedRoot Elkies28.K28Z028.datum612.translatedRoot
    Elkies28.K28Z028.datum610.exponent Elkies28.K28Z028.datum611.exponent Elkies28.K28Z028.datum612.exponent
    Elkies28.K28Z028.datum610.root Elkies28.K28Z028.datum611.root Elkies28.K28Z028.datum612.root
    76027 76028 76029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum610 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum610 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum610 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum611 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum611 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum611 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum612 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum612 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum612 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146334) =
      [(76027, 2), (76028, 2), (76029, 2)])

/-- Fully split scalar CSR row 146335, above 966871. -/
theorem row_146335 : ordinaryPi (FullData.A.row (146335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 966871) := ⟨Elkies28.K28Z028.datum615.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146335 : Fin 149155) 966871
    Elkies28.K28Z028.datum615.translatedRoot Elkies28.K28Z028.datum616.translatedRoot Elkies28.K28Z028.datum617.translatedRoot
    Elkies28.K28Z028.datum615.exponent Elkies28.K28Z028.datum616.exponent Elkies28.K28Z028.datum617.exponent
    Elkies28.K28Z028.datum615.root Elkies28.K28Z028.datum616.root Elkies28.K28Z028.datum617.root
    76032 76033 76034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum615 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum615 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum615 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum616 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum616 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum616 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum617 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum617 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum617 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146335) =
      [(76032, 2), (76033, 2), (76034, 2)])

/-- Fully split scalar CSR row 146336, above 966971. -/
theorem row_146336 : ordinaryPi (FullData.A.row (146336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 966971) := ⟨Elkies28.K28Z028.datum622.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146336 : Fin 149155) 966971
    Elkies28.K28Z028.datum622.translatedRoot Elkies28.K28Z028.datum623.translatedRoot Elkies28.K28Z028.datum624.translatedRoot
    Elkies28.K28Z028.datum622.exponent Elkies28.K28Z028.datum623.exponent Elkies28.K28Z028.datum624.exponent
    Elkies28.K28Z028.datum622.root Elkies28.K28Z028.datum623.root Elkies28.K28Z028.datum624.root
    76039 76040 76041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum622 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum622 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum622 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum623 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum623 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum623 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum624 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum624 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum624 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146336) =
      [(76039, 2), (76040, 2), (76041, 2)])

/-- Fully split scalar CSR row 146337, above 966997. -/
theorem row_146337 : ordinaryPi (FullData.A.row (146337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 966997) := ⟨Elkies28.K28Z028.datum626.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146337 : Fin 149155) 966997
    Elkies28.K28Z028.datum626.translatedRoot Elkies28.K28Z028.datum627.translatedRoot Elkies28.K28Z028.datum628.translatedRoot
    Elkies28.K28Z028.datum626.exponent Elkies28.K28Z028.datum627.exponent Elkies28.K28Z028.datum628.exponent
    Elkies28.K28Z028.datum626.root Elkies28.K28Z028.datum627.root Elkies28.K28Z028.datum628.root
    76043 76044 76045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum626 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum626 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum626 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum627 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum627 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum627 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum628 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum628 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum628 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146337) =
      [(76043, 2), (76044, 2), (76045, 2)])

/-- Fully split scalar CSR row 146338, above 967129. -/
theorem row_146338 : ordinaryPi (FullData.A.row (146338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967129) := ⟨Elkies28.K28Z028.datum631.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146338 : Fin 149155) 967129
    Elkies28.K28Z028.datum631.translatedRoot Elkies28.K28Z028.datum632.translatedRoot Elkies28.K28Z028.datum633.translatedRoot
    Elkies28.K28Z028.datum631.exponent Elkies28.K28Z028.datum632.exponent Elkies28.K28Z028.datum633.exponent
    Elkies28.K28Z028.datum631.root Elkies28.K28Z028.datum632.root Elkies28.K28Z028.datum633.root
    76048 76049 76050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum631 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum631 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum631 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum632 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum632 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum632 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum633 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum633 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum633 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146338) =
      [(76048, 2), (76049, 2), (76050, 2)])

/-- Fully split scalar CSR row 146339, above 967171. -/
theorem row_146339 : ordinaryPi (FullData.A.row (146339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967171) := ⟨Elkies28.K28Z028.datum635.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146339 : Fin 149155) 967171
    Elkies28.K28Z028.datum635.translatedRoot Elkies28.K28Z028.datum636.translatedRoot Elkies28.K28Z028.datum637.translatedRoot
    Elkies28.K28Z028.datum635.exponent Elkies28.K28Z028.datum636.exponent Elkies28.K28Z028.datum637.exponent
    Elkies28.K28Z028.datum635.root Elkies28.K28Z028.datum636.root Elkies28.K28Z028.datum637.root
    76052 76053 76054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum635 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum635 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum635 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum636 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum636 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum636 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum637 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum637 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum637 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146339) =
      [(76052, 2), (76053, 2), (76054, 2)])

/-- Fully split scalar CSR row 146340, above 967259. -/
theorem row_146340 : ordinaryPi (FullData.A.row (146340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967259) := ⟨Elkies28.K28Z028.datum640.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146340 : Fin 149155) 967259
    Elkies28.K28Z028.datum640.translatedRoot Elkies28.K28Z028.datum641.translatedRoot Elkies28.K28Z028.datum642.translatedRoot
    Elkies28.K28Z028.datum640.exponent Elkies28.K28Z028.datum641.exponent Elkies28.K28Z028.datum642.exponent
    Elkies28.K28Z028.datum640.root Elkies28.K28Z028.datum641.root Elkies28.K28Z028.datum642.root
    76057 76058 76059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum640 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum640 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum640 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum641 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum641 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum641 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum642 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum642 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum642 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146340) =
      [(76057, 2), (76058, 2), (76059, 2)])

/-- Fully split scalar CSR row 146341, above 967319. -/
theorem row_146341 : ordinaryPi (FullData.A.row (146341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967319) := ⟨Elkies28.K28Z028.datum644.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146341 : Fin 149155) 967319
    Elkies28.K28Z028.datum644.translatedRoot Elkies28.K28Z028.datum645.translatedRoot Elkies28.K28Z028.datum646.translatedRoot
    Elkies28.K28Z028.datum644.exponent Elkies28.K28Z028.datum645.exponent Elkies28.K28Z028.datum646.exponent
    Elkies28.K28Z028.datum644.root Elkies28.K28Z028.datum645.root Elkies28.K28Z028.datum646.root
    76061 76062 76063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum644 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum644 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum644 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum645 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum645 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum645 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum646 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum646 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum646 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146341) =
      [(76061, 2), (76062, 2), (76063, 2)])

/-- Fully split scalar CSR row 146342, above 967361. -/
theorem row_146342 : ordinaryPi (FullData.A.row (146342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967361) := ⟨Elkies28.K28Z028.datum648.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146342 : Fin 149155) 967361
    Elkies28.K28Z028.datum648.translatedRoot Elkies28.K28Z028.datum649.translatedRoot Elkies28.K28Z028.datum650.translatedRoot
    Elkies28.K28Z028.datum648.exponent Elkies28.K28Z028.datum649.exponent Elkies28.K28Z028.datum650.exponent
    Elkies28.K28Z028.datum648.root Elkies28.K28Z028.datum649.root Elkies28.K28Z028.datum650.root
    76065 76066 76067
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum648 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum648 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum648 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum649 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum649 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum649 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum650 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum650 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum650 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76067, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146342) =
      [(76065, 2), (76066, 2), (76067, 2)])

/-- Fully split scalar CSR row 146343, above 967427. -/
theorem row_146343 : ordinaryPi (FullData.A.row (146343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967427) := ⟨Elkies28.K28Z028.datum654.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146343 : Fin 149155) 967427
    Elkies28.K28Z028.datum654.translatedRoot Elkies28.K28Z028.datum655.translatedRoot Elkies28.K28Z028.datum656.translatedRoot
    Elkies28.K28Z028.datum654.exponent Elkies28.K28Z028.datum655.exponent Elkies28.K28Z028.datum656.exponent
    Elkies28.K28Z028.datum654.root Elkies28.K28Z028.datum655.root Elkies28.K28Z028.datum656.root
    76071 76072 76073
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum654 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum654 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum654 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum655 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum655 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum655 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum656 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum656 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum656 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76073, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146343) =
      [(76071, 2), (76072, 2), (76073, 2)])

/-- Fully split scalar CSR row 146344, above 967751. -/
theorem row_146344 : ordinaryPi (FullData.A.row (146344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967751) := ⟨Elkies28.K28Z028.datum670.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146344 : Fin 149155) 967751
    Elkies28.K28Z028.datum670.translatedRoot Elkies28.K28Z028.datum671.translatedRoot Elkies28.K28Z028.datum672.translatedRoot
    Elkies28.K28Z028.datum670.exponent Elkies28.K28Z028.datum671.exponent Elkies28.K28Z028.datum672.exponent
    Elkies28.K28Z028.datum670.root Elkies28.K28Z028.datum671.root Elkies28.K28Z028.datum672.root
    76087 76088 76089
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum670 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum670 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum670 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum671 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum671 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum671 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum672 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum672 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum672 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76089, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146344) =
      [(76087, 2), (76088, 2), (76089, 2)])

/-- Fully split scalar CSR row 146345, above 967753. -/
theorem row_146345 : ordinaryPi (FullData.A.row (146345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967753) := ⟨Elkies28.K28Z028.datum673.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146345 : Fin 149155) 967753
    Elkies28.K28Z028.datum673.translatedRoot Elkies28.K28Z028.datum674.translatedRoot Elkies28.K28Z028.datum675.translatedRoot
    Elkies28.K28Z028.datum673.exponent Elkies28.K28Z028.datum674.exponent Elkies28.K28Z028.datum675.exponent
    Elkies28.K28Z028.datum673.root Elkies28.K28Z028.datum674.root Elkies28.K28Z028.datum675.root
    76090 76091 76092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum673 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum673 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum673 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum674 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum674 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum674 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum675 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum675 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum675 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146345) =
      [(76090, 2), (76091, 2), (76092, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
