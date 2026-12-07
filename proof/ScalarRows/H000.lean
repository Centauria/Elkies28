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
/-- Fully split scalar CSR row 133645, above 41. -/
theorem row_133645 : ordinaryPi (FullData.A.row (133645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133645 : Fin 149155) 41
    Elkies28.K28R000.datum002.translatedRoot Elkies28.K28R000.datum003.translatedRoot Elkies28.K28R000.datum004.translatedRoot
    Elkies28.K28R000.datum002.exponent Elkies28.K28R000.datum003.exponent Elkies28.K28R000.datum004.exponent
    Elkies28.K28R000.datum002.root Elkies28.K28R000.datum003.root Elkies28.K28R000.datum004.root
    17 18 19
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum002 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum002 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133645) =
      [(17, 2), (18, 2), (19, 2)])

/-- Fully split scalar CSR row 133646, above 59. -/
theorem row_133646 : ordinaryPi (FullData.A.row (133646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59) := ⟨Elkies28.K28R000.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133646 : Fin 149155) 59
    Elkies28.K28R000.datum007.translatedRoot Elkies28.K28R000.datum008.translatedRoot Elkies28.K28R000.datum009.translatedRoot
    Elkies28.K28R000.datum007.exponent Elkies28.K28R000.datum008.exponent Elkies28.K28R000.datum009.exponent
    Elkies28.K28R000.datum007.root Elkies28.K28R000.datum008.root Elkies28.K28R000.datum009.root
    22 23 24
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum007 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum007 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum008 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum008 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133646) =
      [(22, 2), (23, 2), (24, 2)])

/-- Fully split scalar CSR row 133647, above 107. -/
theorem row_133647 : ordinaryPi (FullData.A.row (133647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 107) := ⟨Elkies28.K28R000.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133647 : Fin 149155) 107
    Elkies28.K28R000.datum016.translatedRoot Elkies28.K28R000.datum017.translatedRoot Elkies28.K28R000.datum018.translatedRoot
    Elkies28.K28R000.datum016.exponent Elkies28.K28R000.datum017.exponent Elkies28.K28R000.datum018.exponent
    Elkies28.K28R000.datum016.root Elkies28.K28R000.datum017.root Elkies28.K28R000.datum018.root
    31 32 33
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum016 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum016 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum017 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum017 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum018 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum018 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133647) =
      [(31, 2), (32, 2), (33, 2)])

/-- Fully split scalar CSR row 133648, above 131. -/
theorem row_133648 : ordinaryPi (FullData.A.row (133648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 131) := ⟨Elkies28.K28R000.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133648 : Fin 149155) 131
    Elkies28.K28R000.datum020.translatedRoot Elkies28.K28R000.datum021.translatedRoot Elkies28.K28R000.datum022.translatedRoot
    Elkies28.K28R000.datum020.exponent Elkies28.K28R000.datum021.exponent Elkies28.K28R000.datum022.exponent
    Elkies28.K28R000.datum020.root Elkies28.K28R000.datum021.root Elkies28.K28R000.datum022.root
    35 36 37
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum020 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum020 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum021 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum021 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum022 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum022 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133648) =
      [(35, 2), (36, 2), (37, 2)])

/-- Fully split scalar CSR row 133649, above 137. -/
theorem row_133649 : ordinaryPi (FullData.A.row (133649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 137) := ⟨Elkies28.K28R000.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133649 : Fin 149155) 137
    Elkies28.K28R000.datum023.translatedRoot Elkies28.K28R000.datum024.translatedRoot Elkies28.K28R000.datum025.translatedRoot
    Elkies28.K28R000.datum023.exponent Elkies28.K28R000.datum024.exponent Elkies28.K28R000.datum025.exponent
    Elkies28.K28R000.datum023.root Elkies28.K28R000.datum024.root Elkies28.K28R000.datum025.root
    38 39 40
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum023 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum023 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum024 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum024 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum025 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum025 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133649) =
      [(38, 2), (39, 2), (40, 2)])

/-- Fully split scalar CSR row 133650, above 211. -/
theorem row_133650 : ordinaryPi (FullData.A.row (133650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211) := ⟨Elkies28.K28R000.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133650 : Fin 149155) 211
    Elkies28.K28R000.datum033.translatedRoot Elkies28.K28R000.datum034.translatedRoot Elkies28.K28R000.datum035.translatedRoot
    Elkies28.K28R000.datum033.exponent Elkies28.K28R000.datum034.exponent Elkies28.K28R000.datum035.exponent
    Elkies28.K28R000.datum033.root Elkies28.K28R000.datum034.root Elkies28.K28R000.datum035.root
    48 49 50
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum033 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum033 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨48, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum034 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum034 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum035 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum035 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133650) =
      [(48, 2), (49, 2), (50, 2)])

/-- Fully split scalar CSR row 133651, above 251. -/
theorem row_133651 : ordinaryPi (FullData.A.row (133651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 251) := ⟨Elkies28.K28R000.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133651 : Fin 149155) 251
    Elkies28.K28R000.datum039.translatedRoot Elkies28.K28R000.datum040.translatedRoot Elkies28.K28R000.datum041.translatedRoot
    Elkies28.K28R000.datum039.exponent Elkies28.K28R000.datum040.exponent Elkies28.K28R000.datum041.exponent
    Elkies28.K28R000.datum039.root Elkies28.K28R000.datum040.root Elkies28.K28R000.datum041.root
    54 55 56
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum039 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum039 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum040 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum040 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨56, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133651) =
      [(54, 2), (55, 2), (56, 2)])

/-- Fully split scalar CSR row 133652, above 269. -/
theorem row_133652 : ordinaryPi (FullData.A.row (133652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269) := ⟨Elkies28.K28R000.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133652 : Fin 149155) 269
    Elkies28.K28R000.datum044.translatedRoot Elkies28.K28R000.datum045.translatedRoot Elkies28.K28R000.datum046.translatedRoot
    Elkies28.K28R000.datum044.exponent Elkies28.K28R000.datum045.exponent Elkies28.K28R000.datum046.exponent
    Elkies28.K28R000.datum044.root Elkies28.K28R000.datum045.root Elkies28.K28R000.datum046.root
    59 60 61
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨59, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum046 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum046 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133652) =
      [(59, 2), (60, 2), (61, 2)])

/-- Fully split scalar CSR row 133653, above 271. -/
theorem row_133653 : ordinaryPi (FullData.A.row (133653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 271) := ⟨Elkies28.K28R000.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133653 : Fin 149155) 271
    Elkies28.K28R000.datum047.translatedRoot Elkies28.K28R000.datum048.translatedRoot Elkies28.K28R000.datum049.translatedRoot
    Elkies28.K28R000.datum047.exponent Elkies28.K28R000.datum048.exponent Elkies28.K28R000.datum049.exponent
    Elkies28.K28R000.datum047.root Elkies28.K28R000.datum048.root Elkies28.K28R000.datum049.root
    62 63 64
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum047 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum047 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum048 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum048 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum049 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum049 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133653) =
      [(62, 2), (63, 2), (64, 2)])

/-- Fully split scalar CSR row 133654, above 337. -/
theorem row_133654 : ordinaryPi (FullData.A.row (133654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337) := ⟨Elkies28.K28R000.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133654 : Fin 149155) 337
    Elkies28.K28R000.datum056.translatedRoot Elkies28.K28R000.datum057.translatedRoot Elkies28.K28R000.datum058.translatedRoot
    Elkies28.K28R000.datum056.exponent Elkies28.K28R000.datum057.exponent Elkies28.K28R000.datum058.exponent
    Elkies28.K28R000.datum056.root Elkies28.K28R000.datum057.root Elkies28.K28R000.datum058.root
    71 72 73
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum056 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum056 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum057 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum057 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum058 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum058 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133654) =
      [(71, 2), (72, 2), (73, 2)])

/-- Fully split scalar CSR row 133655, above 347. -/
theorem row_133655 : ordinaryPi (FullData.A.row (133655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 347) := ⟨Elkies28.K28R000.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133655 : Fin 149155) 347
    Elkies28.K28R000.datum059.translatedRoot Elkies28.K28R000.datum060.translatedRoot Elkies28.K28R000.datum061.translatedRoot
    Elkies28.K28R000.datum059.exponent Elkies28.K28R000.datum060.exponent Elkies28.K28R000.datum061.exponent
    Elkies28.K28R000.datum059.root Elkies28.K28R000.datum060.root Elkies28.K28R000.datum061.root
    74 75 76
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum059 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum059 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum060 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum060 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨75, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum061 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum061 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133655) =
      [(74, 2), (75, 2), (76, 2)])

/-- Fully split scalar CSR row 133656, above 373. -/
theorem row_133656 : ordinaryPi (FullData.A.row (133656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373) := ⟨Elkies28.K28R000.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133656 : Fin 149155) 373
    Elkies28.K28R000.datum064.translatedRoot Elkies28.K28R000.datum065.translatedRoot Elkies28.K28R000.datum066.translatedRoot
    Elkies28.K28R000.datum064.exponent Elkies28.K28R000.datum065.exponent Elkies28.K28R000.datum066.exponent
    Elkies28.K28R000.datum064.root Elkies28.K28R000.datum065.root Elkies28.K28R000.datum066.root
    79 80 81
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum064 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum064 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum065 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum065 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum066 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum066 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133656) =
      [(79, 2), (80, 2), (81, 2)])

/-- Fully split scalar CSR row 133657, above 409. -/
theorem row_133657 : ordinaryPi (FullData.A.row (133657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409) := ⟨Elkies28.K28R000.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133657 : Fin 149155) 409
    Elkies28.K28R000.datum070.translatedRoot Elkies28.K28R000.datum071.translatedRoot Elkies28.K28R000.datum072.translatedRoot
    Elkies28.K28R000.datum070.exponent Elkies28.K28R000.datum071.exponent Elkies28.K28R000.datum072.exponent
    Elkies28.K28R000.datum070.root Elkies28.K28R000.datum071.root Elkies28.K28R000.datum072.root
    85 86 87
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum070 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum070 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum071 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum071 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum072 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum072 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨87, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133657) =
      [(85, 2), (86, 2), (87, 2)])

/-- Fully split scalar CSR row 133658, above 433. -/
theorem row_133658 : ordinaryPi (FullData.A.row (133658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433) := ⟨Elkies28.K28R000.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133658 : Fin 149155) 433
    Elkies28.K28R000.datum075.translatedRoot Elkies28.K28R000.datum076.translatedRoot Elkies28.K28R000.datum077.translatedRoot
    Elkies28.K28R000.datum075.exponent Elkies28.K28R000.datum076.exponent Elkies28.K28R000.datum077.exponent
    Elkies28.K28R000.datum075.root Elkies28.K28R000.datum076.root Elkies28.K28R000.datum077.root
    90 91 92
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum075 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum075 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum076 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum076 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum077 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum077 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133658) =
      [(90, 2), (91, 2), (92, 2)])

/-- Fully split scalar CSR row 133659, above 541. -/
theorem row_133659 : ordinaryPi (FullData.A.row (133659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541) := ⟨Elkies28.K28R000.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133659 : Fin 149155) 541
    Elkies28.K28R000.datum087.translatedRoot Elkies28.K28R000.datum088.translatedRoot Elkies28.K28R000.datum089.translatedRoot
    Elkies28.K28R000.datum087.exponent Elkies28.K28R000.datum088.exponent Elkies28.K28R000.datum089.exponent
    Elkies28.K28R000.datum087.root Elkies28.K28R000.datum088.root Elkies28.K28R000.datum089.root
    102 103 104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum087 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum087 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum088 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum088 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum089 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum089 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133659) =
      [(102, 2), (103, 2), (104, 2)])

/-- Fully split scalar CSR row 133660, above 547. -/
theorem row_133660 : ordinaryPi (FullData.A.row (133660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547) := ⟨Elkies28.K28R000.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133660 : Fin 149155) 547
    Elkies28.K28R000.datum090.translatedRoot Elkies28.K28R000.datum091.translatedRoot Elkies28.K28R000.datum092.translatedRoot
    Elkies28.K28R000.datum090.exponent Elkies28.K28R000.datum091.exponent Elkies28.K28R000.datum092.exponent
    Elkies28.K28R000.datum090.root Elkies28.K28R000.datum091.root Elkies28.K28R000.datum092.root
    105 106 107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum090 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum090 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum091 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum091 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum092 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum092 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133660) =
      [(105, 2), (106, 2), (107, 2)])

/-- Fully split scalar CSR row 133661, above 557. -/
theorem row_133661 : ordinaryPi (FullData.A.row (133661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557) := ⟨Elkies28.K28R000.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133661 : Fin 149155) 557
    Elkies28.K28R000.datum093.translatedRoot Elkies28.K28R000.datum094.translatedRoot Elkies28.K28R000.datum095.translatedRoot
    Elkies28.K28R000.datum093.exponent Elkies28.K28R000.datum094.exponent Elkies28.K28R000.datum095.exponent
    Elkies28.K28R000.datum093.root Elkies28.K28R000.datum094.root Elkies28.K28R000.datum095.root
    108 109 110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum093 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum093 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum094 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum094 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum095 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum095 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133661) =
      [(108, 2), (109, 2), (110, 2)])

/-- Fully split scalar CSR row 133662, above 577. -/
theorem row_133662 : ordinaryPi (FullData.A.row (133662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 577) := ⟨Elkies28.K28R000.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133662 : Fin 149155) 577
    Elkies28.K28R000.datum098.translatedRoot Elkies28.K28R000.datum099.translatedRoot Elkies28.K28R000.datum100.translatedRoot
    Elkies28.K28R000.datum098.exponent Elkies28.K28R000.datum099.exponent Elkies28.K28R000.datum100.exponent
    Elkies28.K28R000.datum098.root Elkies28.K28R000.datum099.root Elkies28.K28R000.datum100.root
    113 114 115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum098 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum098 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum099 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum099 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum100 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum100 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133662) =
      [(113, 2), (114, 2), (115, 2)])

/-- Fully split scalar CSR row 133663, above 619. -/
theorem row_133663 : ordinaryPi (FullData.A.row (133663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619) := ⟨Elkies28.K28R000.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133663 : Fin 149155) 619
    Elkies28.K28R000.datum106.translatedRoot Elkies28.K28R000.datum107.translatedRoot Elkies28.K28R000.datum108.translatedRoot
    Elkies28.K28R000.datum106.exponent Elkies28.K28R000.datum107.exponent Elkies28.K28R000.datum108.exponent
    Elkies28.K28R000.datum106.root Elkies28.K28R000.datum107.root Elkies28.K28R000.datum108.root
    121 122 123
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum106 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum106 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum107 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum107 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum108 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum108 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨123, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133663) =
      [(121, 2), (122, 2), (123, 2)])

/-- Fully split scalar CSR row 133664, above 641. -/
theorem row_133664 : ordinaryPi (FullData.A.row (133664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 641) := ⟨Elkies28.K28R000.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133664 : Fin 149155) 641
    Elkies28.K28R000.datum109.translatedRoot Elkies28.K28R000.datum110.translatedRoot Elkies28.K28R000.datum111.translatedRoot
    Elkies28.K28R000.datum109.exponent Elkies28.K28R000.datum110.exponent Elkies28.K28R000.datum111.exponent
    Elkies28.K28R000.datum109.root Elkies28.K28R000.datum110.root Elkies28.K28R000.datum111.root
    124 125 126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum109 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum109 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum110 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum110 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133664) =
      [(124, 2), (125, 2), (126, 2)])

/-- Fully split scalar CSR row 133665, above 643. -/
theorem row_133665 : ordinaryPi (FullData.A.row (133665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 643) := ⟨Elkies28.K28R000.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133665 : Fin 149155) 643
    Elkies28.K28R000.datum112.translatedRoot Elkies28.K28R000.datum113.translatedRoot Elkies28.K28R000.datum114.translatedRoot
    Elkies28.K28R000.datum112.exponent Elkies28.K28R000.datum113.exponent Elkies28.K28R000.datum114.exponent
    Elkies28.K28R000.datum112.root Elkies28.K28R000.datum113.root Elkies28.K28R000.datum114.root
    127 128 129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum112 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum112 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum113 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum113 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum114 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum114 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133665) =
      [(127, 2), (128, 2), (129, 2)])

/-- Fully split scalar CSR row 133666, above 659. -/
theorem row_133666 : ordinaryPi (FullData.A.row (133666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 659) := ⟨Elkies28.K28R000.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133666 : Fin 149155) 659
    Elkies28.K28R000.datum116.translatedRoot Elkies28.K28R000.datum117.translatedRoot Elkies28.K28R000.datum118.translatedRoot
    Elkies28.K28R000.datum116.exponent Elkies28.K28R000.datum117.exponent Elkies28.K28R000.datum118.exponent
    Elkies28.K28R000.datum116.root Elkies28.K28R000.datum117.root Elkies28.K28R000.datum118.root
    131 132 133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum117 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum117 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum118 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum118 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133666) =
      [(131, 2), (132, 2), (133, 2)])

/-- Fully split scalar CSR row 133667, above 709. -/
theorem row_133667 : ordinaryPi (FullData.A.row (133667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 709) := ⟨Elkies28.K28R000.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133667 : Fin 149155) 709
    Elkies28.K28R000.datum121.translatedRoot Elkies28.K28R000.datum122.translatedRoot Elkies28.K28R000.datum123.translatedRoot
    Elkies28.K28R000.datum121.exponent Elkies28.K28R000.datum122.exponent Elkies28.K28R000.datum123.exponent
    Elkies28.K28R000.datum121.root Elkies28.K28R000.datum122.root Elkies28.K28R000.datum123.root
    136 137 138
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum121 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum121 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum122 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum122 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum123 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum123 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨138, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133667) =
      [(136, 2), (137, 2), (138, 2)])

/-- Fully split scalar CSR row 133668, above 769. -/
theorem row_133668 : ordinaryPi (FullData.A.row (133668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 769) := ⟨Elkies28.K28R000.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133668 : Fin 149155) 769
    Elkies28.K28R000.datum131.translatedRoot Elkies28.K28R000.datum132.translatedRoot Elkies28.K28R000.datum133.translatedRoot
    Elkies28.K28R000.datum131.exponent Elkies28.K28R000.datum132.exponent Elkies28.K28R000.datum133.exponent
    Elkies28.K28R000.datum131.root Elkies28.K28R000.datum132.root Elkies28.K28R000.datum133.root
    146 147 148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum131 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum131 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum132 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum132 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum133 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum133 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133668) =
      [(146, 2), (147, 2), (148, 2)])

/-- Fully split scalar CSR row 133669, above 773. -/
theorem row_133669 : ordinaryPi (FullData.A.row (133669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 773) := ⟨Elkies28.K28R000.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133669 : Fin 149155) 773
    Elkies28.K28R000.datum134.translatedRoot Elkies28.K28R000.datum135.translatedRoot Elkies28.K28R000.datum136.translatedRoot
    Elkies28.K28R000.datum134.exponent Elkies28.K28R000.datum135.exponent Elkies28.K28R000.datum136.exponent
    Elkies28.K28R000.datum134.root Elkies28.K28R000.datum135.root Elkies28.K28R000.datum136.root
    149 150 151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum134 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum134 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum135 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum135 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum136 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum136 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133669) =
      [(149, 2), (150, 2), (151, 2)])

/-- Fully split scalar CSR row 133670, above 797. -/
theorem row_133670 : ordinaryPi (FullData.A.row (133670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 797) := ⟨Elkies28.K28R000.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133670 : Fin 149155) 797
    Elkies28.K28R000.datum138.translatedRoot Elkies28.K28R000.datum139.translatedRoot Elkies28.K28R000.datum140.translatedRoot
    Elkies28.K28R000.datum138.exponent Elkies28.K28R000.datum139.exponent Elkies28.K28R000.datum140.exponent
    Elkies28.K28R000.datum138.root Elkies28.K28R000.datum139.root Elkies28.K28R000.datum140.root
    153 154 155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum138 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum138 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum139 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum139 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum140 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum140 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133670) =
      [(153, 2), (154, 2), (155, 2)])

/-- Fully split scalar CSR row 133671, above 821. -/
theorem row_133671 : ordinaryPi (FullData.A.row (133671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 821) := ⟨Elkies28.K28R000.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133671 : Fin 149155) 821
    Elkies28.K28R000.datum142.translatedRoot Elkies28.K28R000.datum143.translatedRoot Elkies28.K28R000.datum144.translatedRoot
    Elkies28.K28R000.datum142.exponent Elkies28.K28R000.datum143.exponent Elkies28.K28R000.datum144.exponent
    Elkies28.K28R000.datum142.root Elkies28.K28R000.datum143.root Elkies28.K28R000.datum144.root
    157 158 159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum142 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum142 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum143 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum143 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum144 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum144 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133671) =
      [(157, 2), (158, 2), (159, 2)])

/-- Fully split scalar CSR row 133672, above 907. -/
theorem row_133672 : ordinaryPi (FullData.A.row (133672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 907) := ⟨Elkies28.K28R000.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133672 : Fin 149155) 907
    Elkies28.K28R000.datum153.translatedRoot Elkies28.K28R000.datum154.translatedRoot Elkies28.K28R000.datum155.translatedRoot
    Elkies28.K28R000.datum153.exponent Elkies28.K28R000.datum154.exponent Elkies28.K28R000.datum155.exponent
    Elkies28.K28R000.datum153.root Elkies28.K28R000.datum154.root Elkies28.K28R000.datum155.root
    168 169 170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum153 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum153 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum154 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum154 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133672) =
      [(168, 2), (169, 2), (170, 2)])

/-- Fully split scalar CSR row 133673, above 947. -/
theorem row_133673 : ordinaryPi (FullData.A.row (133673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 947) := ⟨Elkies28.K28R000.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133673 : Fin 149155) 947
    Elkies28.K28R000.datum159.translatedRoot Elkies28.K28R000.datum160.translatedRoot Elkies28.K28R000.datum161.translatedRoot
    Elkies28.K28R000.datum159.exponent Elkies28.K28R000.datum160.exponent Elkies28.K28R000.datum161.exponent
    Elkies28.K28R000.datum159.root Elkies28.K28R000.datum160.root Elkies28.K28R000.datum161.root
    174 175 176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum159 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum159 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum160 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum160 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum161 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum161 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133673) =
      [(174, 2), (175, 2), (176, 2)])

/-- Fully split scalar CSR row 133674, above 953. -/
theorem row_133674 : ordinaryPi (FullData.A.row (133674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 953) := ⟨Elkies28.K28R000.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133674 : Fin 149155) 953
    Elkies28.K28R000.datum162.translatedRoot Elkies28.K28R000.datum163.translatedRoot Elkies28.K28R000.datum164.translatedRoot
    Elkies28.K28R000.datum162.exponent Elkies28.K28R000.datum163.exponent Elkies28.K28R000.datum164.exponent
    Elkies28.K28R000.datum162.root Elkies28.K28R000.datum163.root Elkies28.K28R000.datum164.root
    177 178 179
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum162 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum162 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum163 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum163 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum164 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum164 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨179, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133674) =
      [(177, 2), (178, 2), (179, 2)])

/-- Fully split scalar CSR row 133675, above 967. -/
theorem row_133675 : ordinaryPi (FullData.A.row (133675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967) := ⟨Elkies28.K28R000.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133675 : Fin 149155) 967
    Elkies28.K28R000.datum165.translatedRoot Elkies28.K28R000.datum166.translatedRoot Elkies28.K28R000.datum167.translatedRoot
    Elkies28.K28R000.datum165.exponent Elkies28.K28R000.datum166.exponent Elkies28.K28R000.datum167.exponent
    Elkies28.K28R000.datum165.root Elkies28.K28R000.datum166.root Elkies28.K28R000.datum167.root
    180 181 182
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum165 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum165 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum166 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum166 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum167 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum167 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨182, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133675) =
      [(180, 2), (181, 2), (182, 2)])

/-- Fully split scalar CSR row 133676, above 997. -/
theorem row_133676 : ordinaryPi (FullData.A.row (133676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 997) := ⟨Elkies28.K28R000.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133676 : Fin 149155) 997
    Elkies28.K28R000.datum170.translatedRoot Elkies28.K28R000.datum171.translatedRoot Elkies28.K28R000.datum172.translatedRoot
    Elkies28.K28R000.datum170.exponent Elkies28.K28R000.datum171.exponent Elkies28.K28R000.datum172.exponent
    Elkies28.K28R000.datum170.root Elkies28.K28R000.datum171.root Elkies28.K28R000.datum172.root
    185 186 187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum170 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum170 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum171 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum171 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum172 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum172 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133676) =
      [(185, 2), (186, 2), (187, 2)])

/-- Fully split scalar CSR row 133677, above 1013. -/
theorem row_133677 : ordinaryPi (FullData.A.row (133677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1013) := ⟨Elkies28.K28R000.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133677 : Fin 149155) 1013
    Elkies28.K28R000.datum174.translatedRoot Elkies28.K28R000.datum175.translatedRoot Elkies28.K28R000.datum176.translatedRoot
    Elkies28.K28R000.datum174.exponent Elkies28.K28R000.datum175.exponent Elkies28.K28R000.datum176.exponent
    Elkies28.K28R000.datum174.root Elkies28.K28R000.datum175.root Elkies28.K28R000.datum176.root
    189 190 191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum174 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum174 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum175 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum175 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum176 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum176 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133677) =
      [(189, 2), (190, 2), (191, 2)])

/-- Fully split scalar CSR row 133678, above 1019. -/
theorem row_133678 : ordinaryPi (FullData.A.row (133678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1019) := ⟨Elkies28.K28R000.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133678 : Fin 149155) 1019
    Elkies28.K28R000.datum177.translatedRoot Elkies28.K28R000.datum178.translatedRoot Elkies28.K28R000.datum179.translatedRoot
    Elkies28.K28R000.datum177.exponent Elkies28.K28R000.datum178.exponent Elkies28.K28R000.datum179.exponent
    Elkies28.K28R000.datum177.root Elkies28.K28R000.datum178.root Elkies28.K28R000.datum179.root
    192 193 194
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum177 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum177 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum178 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum178 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum179 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum179 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨194, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133678) =
      [(192, 2), (193, 2), (194, 2)])

/-- Fully split scalar CSR row 133679, above 1049. -/
theorem row_133679 : ordinaryPi (FullData.A.row (133679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1049) := ⟨Elkies28.K28R000.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133679 : Fin 149155) 1049
    Elkies28.K28R000.datum181.translatedRoot Elkies28.K28R000.datum182.translatedRoot Elkies28.K28R000.datum183.translatedRoot
    Elkies28.K28R000.datum181.exponent Elkies28.K28R000.datum182.exponent Elkies28.K28R000.datum183.exponent
    Elkies28.K28R000.datum181.root Elkies28.K28R000.datum182.root Elkies28.K28R000.datum183.root
    196 197 198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum181 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum181 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum182 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum182 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum183 ∈ Elkies28.K28C000.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum183 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133679) =
      [(196, 2), (197, 2), (198, 2)])

/-- Fully split scalar CSR row 133680, above 1069. -/
theorem row_133680 : ordinaryPi (FullData.A.row (133680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1069) := ⟨Elkies28.K28R000.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133680 : Fin 149155) 1069
    Elkies28.K28R000.datum187.translatedRoot Elkies28.K28R000.datum188.translatedRoot Elkies28.K28R000.datum189.translatedRoot
    Elkies28.K28R000.datum187.exponent Elkies28.K28R000.datum188.exponent Elkies28.K28R000.datum189.exponent
    Elkies28.K28R000.datum187.root Elkies28.K28R000.datum188.root Elkies28.K28R000.datum189.root
    202 203 204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum187 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum187 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum188 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum188 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum189 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum189 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133680) =
      [(202, 2), (203, 2), (204, 2)])

/-- Fully split scalar CSR row 133681, above 1153. -/
theorem row_133681 : ordinaryPi (FullData.A.row (133681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153) := ⟨Elkies28.K28R000.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133681 : Fin 149155) 1153
    Elkies28.K28R000.datum198.translatedRoot Elkies28.K28R000.datum199.translatedRoot Elkies28.K28R001.datum000.translatedRoot
    Elkies28.K28R000.datum198.exponent Elkies28.K28R000.datum199.exponent Elkies28.K28R001.datum000.exponent
    Elkies28.K28R000.datum198.root Elkies28.K28R000.datum199.root Elkies28.K28R001.datum000.root
    213 214 215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum198 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum198 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum199 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum199 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum000 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum000 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133681) =
      [(213, 2), (214, 2), (215, 2)])

/-- Fully split scalar CSR row 133682, above 1181. -/
theorem row_133682 : ordinaryPi (FullData.A.row (133682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1181) := ⟨Elkies28.K28R001.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133682 : Fin 149155) 1181
    Elkies28.K28R001.datum003.translatedRoot Elkies28.K28R001.datum004.translatedRoot Elkies28.K28R001.datum005.translatedRoot
    Elkies28.K28R001.datum003.exponent Elkies28.K28R001.datum004.exponent Elkies28.K28R001.datum005.exponent
    Elkies28.K28R001.datum003.root Elkies28.K28R001.datum004.root Elkies28.K28R001.datum005.root
    218 219 220
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum003 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum003 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum004 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum004 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum005 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum005 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨220, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133682) =
      [(218, 2), (219, 2), (220, 2)])

/-- Fully split scalar CSR row 133683, above 1193. -/
theorem row_133683 : ordinaryPi (FullData.A.row (133683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1193) := ⟨Elkies28.K28R001.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133683 : Fin 149155) 1193
    Elkies28.K28R001.datum006.translatedRoot Elkies28.K28R001.datum007.translatedRoot Elkies28.K28R001.datum008.translatedRoot
    Elkies28.K28R001.datum006.exponent Elkies28.K28R001.datum007.exponent Elkies28.K28R001.datum008.exponent
    Elkies28.K28R001.datum006.root Elkies28.K28R001.datum007.root Elkies28.K28R001.datum008.root
    221 222 223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum006 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum006 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum007 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum007 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum008 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum008 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133683) =
      [(221, 2), (222, 2), (223, 2)])

/-- Fully split scalar CSR row 133684, above 1237. -/
theorem row_133684 : ordinaryPi (FullData.A.row (133684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1237) := ⟨Elkies28.K28R001.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133684 : Fin 149155) 1237
    Elkies28.K28R001.datum011.translatedRoot Elkies28.K28R001.datum012.translatedRoot Elkies28.K28R001.datum013.translatedRoot
    Elkies28.K28R001.datum011.exponent Elkies28.K28R001.datum012.exponent Elkies28.K28R001.datum013.exponent
    Elkies28.K28R001.datum011.root Elkies28.K28R001.datum012.root Elkies28.K28R001.datum013.root
    226 227 228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum011 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum011 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum012 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum012 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum013 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum013 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133684) =
      [(226, 2), (227, 2), (228, 2)])

/-- Fully split scalar CSR row 133685, above 1259. -/
theorem row_133685 : ordinaryPi (FullData.A.row (133685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1259) := ⟨Elkies28.K28R001.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133685 : Fin 149155) 1259
    Elkies28.K28R001.datum015.translatedRoot Elkies28.K28R001.datum016.translatedRoot Elkies28.K28R001.datum017.translatedRoot
    Elkies28.K28R001.datum015.exponent Elkies28.K28R001.datum016.exponent Elkies28.K28R001.datum017.exponent
    Elkies28.K28R001.datum015.root Elkies28.K28R001.datum016.root Elkies28.K28R001.datum017.root
    230 231 232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum015 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum015 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum016 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum016 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum017 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum017 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133685) =
      [(230, 2), (231, 2), (232, 2)])

/-- Fully split scalar CSR row 133686, above 1283. -/
theorem row_133686 : ordinaryPi (FullData.A.row (133686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1283) := ⟨Elkies28.K28R001.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133686 : Fin 149155) 1283
    Elkies28.K28R001.datum018.translatedRoot Elkies28.K28R001.datum019.translatedRoot Elkies28.K28R001.datum020.translatedRoot
    Elkies28.K28R001.datum018.exponent Elkies28.K28R001.datum019.exponent Elkies28.K28R001.datum020.exponent
    Elkies28.K28R001.datum018.root Elkies28.K28R001.datum019.root Elkies28.K28R001.datum020.root
    233 234 235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum018 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum018 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum019 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum019 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum020 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum020 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133686) =
      [(233, 2), (234, 2), (235, 2)])

/-- Fully split scalar CSR row 133687, above 1297. -/
theorem row_133687 : ordinaryPi (FullData.A.row (133687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1297) := ⟨Elkies28.K28R001.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133687 : Fin 149155) 1297
    Elkies28.K28R001.datum022.translatedRoot Elkies28.K28R001.datum023.translatedRoot Elkies28.K28R001.datum024.translatedRoot
    Elkies28.K28R001.datum022.exponent Elkies28.K28R001.datum023.exponent Elkies28.K28R001.datum024.exponent
    Elkies28.K28R001.datum022.root Elkies28.K28R001.datum023.root Elkies28.K28R001.datum024.root
    237 238 239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum022 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum022 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum023 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum023 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum024 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum024 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133687) =
      [(237, 2), (238, 2), (239, 2)])

/-- Fully split scalar CSR row 133688, above 1451. -/
theorem row_133688 : ordinaryPi (FullData.A.row (133688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1451) := ⟨Elkies28.K28R001.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133688 : Fin 149155) 1451
    Elkies28.K28R001.datum035.translatedRoot Elkies28.K28R001.datum036.translatedRoot Elkies28.K28R001.datum037.translatedRoot
    Elkies28.K28R001.datum035.exponent Elkies28.K28R001.datum036.exponent Elkies28.K28R001.datum037.exponent
    Elkies28.K28R001.datum035.root Elkies28.K28R001.datum036.root Elkies28.K28R001.datum037.root
    250 251 252
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum035 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum035 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum036 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum036 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum037 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum037 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨252, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133688) =
      [(250, 2), (251, 2), (252, 2)])

/-- Fully split scalar CSR row 133689, above 1559. -/
theorem row_133689 : ordinaryPi (FullData.A.row (133689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1559) := ⟨Elkies28.K28R001.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133689 : Fin 149155) 1559
    Elkies28.K28R001.datum047.translatedRoot Elkies28.K28R001.datum048.translatedRoot Elkies28.K28R001.datum049.translatedRoot
    Elkies28.K28R001.datum047.exponent Elkies28.K28R001.datum048.exponent Elkies28.K28R001.datum049.exponent
    Elkies28.K28R001.datum047.root Elkies28.K28R001.datum048.root Elkies28.K28R001.datum049.root
    262 263 264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum047 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum047 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum048 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum048 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum049 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum049 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133689) =
      [(262, 2), (263, 2), (264, 2)])

/-- Fully split scalar CSR row 133690, above 1579. -/
theorem row_133690 : ordinaryPi (FullData.A.row (133690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1579) := ⟨Elkies28.K28R001.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133690 : Fin 149155) 1579
    Elkies28.K28R001.datum051.translatedRoot Elkies28.K28R001.datum052.translatedRoot Elkies28.K28R001.datum053.translatedRoot
    Elkies28.K28R001.datum051.exponent Elkies28.K28R001.datum052.exponent Elkies28.K28R001.datum053.exponent
    Elkies28.K28R001.datum051.root Elkies28.K28R001.datum052.root Elkies28.K28R001.datum053.root
    266 267 268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum051 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum051 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum052 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum052 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum053 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum053 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133690) =
      [(266, 2), (267, 2), (268, 2)])

/-- Fully split scalar CSR row 133691, above 1597. -/
theorem row_133691 : ordinaryPi (FullData.A.row (133691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1597) := ⟨Elkies28.K28R001.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133691 : Fin 149155) 1597
    Elkies28.K28R001.datum054.translatedRoot Elkies28.K28R001.datum055.translatedRoot Elkies28.K28R001.datum056.translatedRoot
    Elkies28.K28R001.datum054.exponent Elkies28.K28R001.datum055.exponent Elkies28.K28R001.datum056.exponent
    Elkies28.K28R001.datum054.root Elkies28.K28R001.datum055.root Elkies28.K28R001.datum056.root
    269 270 271
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum054 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum054 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum055 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum055 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum056 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum056 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨271, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133691) =
      [(269, 2), (270, 2), (271, 2)])

/-- Fully split scalar CSR row 133692, above 1621. -/
theorem row_133692 : ordinaryPi (FullData.A.row (133692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1621) := ⟨Elkies28.K28R001.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133692 : Fin 149155) 1621
    Elkies28.K28R001.datum059.translatedRoot Elkies28.K28R001.datum060.translatedRoot Elkies28.K28R001.datum061.translatedRoot
    Elkies28.K28R001.datum059.exponent Elkies28.K28R001.datum060.exponent Elkies28.K28R001.datum061.exponent
    Elkies28.K28R001.datum059.root Elkies28.K28R001.datum060.root Elkies28.K28R001.datum061.root
    274 275 276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum059 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum059 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum060 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum060 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum061 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum061 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133692) =
      [(274, 2), (275, 2), (276, 2)])

/-- Fully split scalar CSR row 133693, above 1709. -/
theorem row_133693 : ordinaryPi (FullData.A.row (133693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1709) := ⟨Elkies28.K28R001.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133693 : Fin 149155) 1709
    Elkies28.K28R001.datum068.translatedRoot Elkies28.K28R001.datum069.translatedRoot Elkies28.K28R001.datum070.translatedRoot
    Elkies28.K28R001.datum068.exponent Elkies28.K28R001.datum069.exponent Elkies28.K28R001.datum070.exponent
    Elkies28.K28R001.datum068.root Elkies28.K28R001.datum069.root Elkies28.K28R001.datum070.root
    283 284 285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum068 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum068 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum069 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum069 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum070 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum070 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133693) =
      [(283, 2), (284, 2), (285, 2)])

/-- Fully split scalar CSR row 133694, above 1747. -/
theorem row_133694 : ordinaryPi (FullData.A.row (133694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1747) := ⟨Elkies28.K28R001.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133694 : Fin 149155) 1747
    Elkies28.K28R001.datum071.translatedRoot Elkies28.K28R001.datum072.translatedRoot Elkies28.K28R001.datum073.translatedRoot
    Elkies28.K28R001.datum071.exponent Elkies28.K28R001.datum072.exponent Elkies28.K28R001.datum073.exponent
    Elkies28.K28R001.datum071.root Elkies28.K28R001.datum072.root Elkies28.K28R001.datum073.root
    286 287 288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum071 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum071 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum072 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum072 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum073 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum073 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133694) =
      [(286, 2), (287, 2), (288, 2)])

/-- Fully split scalar CSR row 133695, above 1823. -/
theorem row_133695 : ordinaryPi (FullData.A.row (133695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1823) := ⟨Elkies28.K28R001.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133695 : Fin 149155) 1823
    Elkies28.K28R001.datum080.translatedRoot Elkies28.K28R001.datum081.translatedRoot Elkies28.K28R001.datum082.translatedRoot
    Elkies28.K28R001.datum080.exponent Elkies28.K28R001.datum081.exponent Elkies28.K28R001.datum082.exponent
    Elkies28.K28R001.datum080.root Elkies28.K28R001.datum081.root Elkies28.K28R001.datum082.root
    295 296 297
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum080 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum080 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum081 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum081 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum082 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum082 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨297, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133695) =
      [(295, 2), (296, 2), (297, 2)])

/-- Fully split scalar CSR row 133696, above 1901. -/
theorem row_133696 : ordinaryPi (FullData.A.row (133696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1901) := ⟨Elkies28.K28R001.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133696 : Fin 149155) 1901
    Elkies28.K28R001.datum086.translatedRoot Elkies28.K28R001.datum087.translatedRoot Elkies28.K28R001.datum088.translatedRoot
    Elkies28.K28R001.datum086.exponent Elkies28.K28R001.datum087.exponent Elkies28.K28R001.datum088.exponent
    Elkies28.K28R001.datum086.root Elkies28.K28R001.datum087.root Elkies28.K28R001.datum088.root
    301 302 303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum086 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum086 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum087 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum087 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum088 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum088 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133696) =
      [(301, 2), (302, 2), (303, 2)])

/-- Fully split scalar CSR row 133697, above 1979. -/
theorem row_133697 : ordinaryPi (FullData.A.row (133697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1979) := ⟨Elkies28.K28R001.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133697 : Fin 149155) 1979
    Elkies28.K28R001.datum092.translatedRoot Elkies28.K28R001.datum093.translatedRoot Elkies28.K28R001.datum094.translatedRoot
    Elkies28.K28R001.datum092.exponent Elkies28.K28R001.datum093.exponent Elkies28.K28R001.datum094.exponent
    Elkies28.K28R001.datum092.root Elkies28.K28R001.datum093.root Elkies28.K28R001.datum094.root
    307 308 309
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum092 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum092 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum093 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum093 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum094 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum094 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨309, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133697) =
      [(307, 2), (308, 2), (309, 2)])

/-- Fully split scalar CSR row 133698, above 2087. -/
theorem row_133698 : ordinaryPi (FullData.A.row (133698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2087) := ⟨Elkies28.K28R001.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133698 : Fin 149155) 2087
    Elkies28.K28R001.datum103.translatedRoot Elkies28.K28R001.datum104.translatedRoot Elkies28.K28R001.datum105.translatedRoot
    Elkies28.K28R001.datum103.exponent Elkies28.K28R001.datum104.exponent Elkies28.K28R001.datum105.exponent
    Elkies28.K28R001.datum103.root Elkies28.K28R001.datum104.root Elkies28.K28R001.datum105.root
    318 319 320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum103 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum103 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum104 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum104 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum105 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum105 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133698) =
      [(318, 2), (319, 2), (320, 2)])

/-- Fully split scalar CSR row 133699, above 2113. -/
theorem row_133699 : ordinaryPi (FullData.A.row (133699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2113) := ⟨Elkies28.K28R001.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133699 : Fin 149155) 2113
    Elkies28.K28R001.datum109.translatedRoot Elkies28.K28R001.datum110.translatedRoot Elkies28.K28R001.datum111.translatedRoot
    Elkies28.K28R001.datum109.exponent Elkies28.K28R001.datum110.exponent Elkies28.K28R001.datum111.exponent
    Elkies28.K28R001.datum109.root Elkies28.K28R001.datum110.root Elkies28.K28R001.datum111.root
    324 325 326
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum109 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum109 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum110 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum110 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨326, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133699) =
      [(324, 2), (325, 2), (326, 2)])

/-- Fully split scalar CSR row 133700, above 2287. -/
theorem row_133700 : ordinaryPi (FullData.A.row (133700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2287) := ⟨Elkies28.K28R001.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133700 : Fin 149155) 2287
    Elkies28.K28R001.datum125.translatedRoot Elkies28.K28R001.datum126.translatedRoot Elkies28.K28R001.datum127.translatedRoot
    Elkies28.K28R001.datum125.exponent Elkies28.K28R001.datum126.exponent Elkies28.K28R001.datum127.exponent
    Elkies28.K28R001.datum125.root Elkies28.K28R001.datum126.root Elkies28.K28R001.datum127.root
    340 341 342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum125 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum125 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum126 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum126 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum127 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum127 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133700) =
      [(340, 2), (341, 2), (342, 2)])

/-- Fully split scalar CSR row 133701, above 2293. -/
theorem row_133701 : ordinaryPi (FullData.A.row (133701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2293) := ⟨Elkies28.K28R001.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133701 : Fin 149155) 2293
    Elkies28.K28R001.datum128.translatedRoot Elkies28.K28R001.datum129.translatedRoot Elkies28.K28R001.datum130.translatedRoot
    Elkies28.K28R001.datum128.exponent Elkies28.K28R001.datum129.exponent Elkies28.K28R001.datum130.exponent
    Elkies28.K28R001.datum128.root Elkies28.K28R001.datum129.root Elkies28.K28R001.datum130.root
    343 344 345
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum128 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum128 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum129 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum129 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum130 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum130 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨345, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133701) =
      [(343, 2), (344, 2), (345, 2)])

/-- Fully split scalar CSR row 133702, above 2347. -/
theorem row_133702 : ordinaryPi (FullData.A.row (133702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2347) := ⟨Elkies28.K28R001.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133702 : Fin 149155) 2347
    Elkies28.K28R001.datum135.translatedRoot Elkies28.K28R001.datum136.translatedRoot Elkies28.K28R001.datum137.translatedRoot
    Elkies28.K28R001.datum135.exponent Elkies28.K28R001.datum136.exponent Elkies28.K28R001.datum137.exponent
    Elkies28.K28R001.datum135.root Elkies28.K28R001.datum136.root Elkies28.K28R001.datum137.root
    350 351 352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum135 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum135 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum136 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum136 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum137 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum137 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133702) =
      [(350, 2), (351, 2), (352, 2)])

/-- Fully split scalar CSR row 133703, above 2357. -/
theorem row_133703 : ordinaryPi (FullData.A.row (133703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2357) := ⟨Elkies28.K28R001.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133703 : Fin 149155) 2357
    Elkies28.K28R001.datum138.translatedRoot Elkies28.K28R001.datum139.translatedRoot Elkies28.K28R001.datum140.translatedRoot
    Elkies28.K28R001.datum138.exponent Elkies28.K28R001.datum139.exponent Elkies28.K28R001.datum140.exponent
    Elkies28.K28R001.datum138.root Elkies28.K28R001.datum139.root Elkies28.K28R001.datum140.root
    353 354 355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum138 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum138 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum139 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum139 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum140 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum140 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133703) =
      [(353, 2), (354, 2), (355, 2)])

/-- Fully split scalar CSR row 133704, above 2381. -/
theorem row_133704 : ordinaryPi (FullData.A.row (133704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2381) := ⟨Elkies28.K28R001.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133704 : Fin 149155) 2381
    Elkies28.K28R001.datum141.translatedRoot Elkies28.K28R001.datum142.translatedRoot Elkies28.K28R001.datum143.translatedRoot
    Elkies28.K28R001.datum141.exponent Elkies28.K28R001.datum142.exponent Elkies28.K28R001.datum143.exponent
    Elkies28.K28R001.datum141.root Elkies28.K28R001.datum142.root Elkies28.K28R001.datum143.root
    356 357 358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum141 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum141 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum142 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum142 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum143 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum143 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133704) =
      [(356, 2), (357, 2), (358, 2)])

/-- Fully split scalar CSR row 133705, above 2551. -/
theorem row_133705 : ordinaryPi (FullData.A.row (133705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2551) := ⟨Elkies28.K28R001.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133705 : Fin 149155) 2551
    Elkies28.K28R001.datum155.translatedRoot Elkies28.K28R001.datum156.translatedRoot Elkies28.K28R001.datum157.translatedRoot
    Elkies28.K28R001.datum155.exponent Elkies28.K28R001.datum156.exponent Elkies28.K28R001.datum157.exponent
    Elkies28.K28R001.datum155.root Elkies28.K28R001.datum156.root Elkies28.K28R001.datum157.root
    370 371 372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum155 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum155 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum156 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum156 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum157 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum157 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133705) =
      [(370, 2), (371, 2), (372, 2)])

/-- Fully split scalar CSR row 133706, above 2579. -/
theorem row_133706 : ordinaryPi (FullData.A.row (133706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2579) := ⟨Elkies28.K28R001.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133706 : Fin 149155) 2579
    Elkies28.K28R001.datum159.translatedRoot Elkies28.K28R001.datum160.translatedRoot Elkies28.K28R001.datum161.translatedRoot
    Elkies28.K28R001.datum159.exponent Elkies28.K28R001.datum160.exponent Elkies28.K28R001.datum161.exponent
    Elkies28.K28R001.datum159.root Elkies28.K28R001.datum160.root Elkies28.K28R001.datum161.root
    374 375 376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum159 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum159 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum160 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum160 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum161 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum161 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133706) =
      [(374, 2), (375, 2), (376, 2)])

/-- Fully split scalar CSR row 133707, above 2633. -/
theorem row_133707 : ordinaryPi (FullData.A.row (133707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2633) := ⟨Elkies28.K28R001.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133707 : Fin 149155) 2633
    Elkies28.K28R001.datum164.translatedRoot Elkies28.K28R001.datum165.translatedRoot Elkies28.K28R001.datum166.translatedRoot
    Elkies28.K28R001.datum164.exponent Elkies28.K28R001.datum165.exponent Elkies28.K28R001.datum166.exponent
    Elkies28.K28R001.datum164.root Elkies28.K28R001.datum165.root Elkies28.K28R001.datum166.root
    379 380 381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum164 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum164 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum165 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum165 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum166 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum166 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133707) =
      [(379, 2), (380, 2), (381, 2)])

/-- Fully split scalar CSR row 133708, above 2659. -/
theorem row_133708 : ordinaryPi (FullData.A.row (133708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2659) := ⟨Elkies28.K28R001.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133708 : Fin 149155) 2659
    Elkies28.K28R001.datum169.translatedRoot Elkies28.K28R001.datum170.translatedRoot Elkies28.K28R001.datum171.translatedRoot
    Elkies28.K28R001.datum169.exponent Elkies28.K28R001.datum170.exponent Elkies28.K28R001.datum171.exponent
    Elkies28.K28R001.datum169.root Elkies28.K28R001.datum170.root Elkies28.K28R001.datum171.root
    384 385 386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum169 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum169 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum170 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum170 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum171 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum171 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133708) =
      [(384, 2), (385, 2), (386, 2)])

/-- Fully split scalar CSR row 133709, above 2693. -/
theorem row_133709 : ordinaryPi (FullData.A.row (133709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2693) := ⟨Elkies28.K28R001.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133709 : Fin 149155) 2693
    Elkies28.K28R001.datum174.translatedRoot Elkies28.K28R001.datum175.translatedRoot Elkies28.K28R001.datum176.translatedRoot
    Elkies28.K28R001.datum174.exponent Elkies28.K28R001.datum175.exponent Elkies28.K28R001.datum176.exponent
    Elkies28.K28R001.datum174.root Elkies28.K28R001.datum175.root Elkies28.K28R001.datum176.root
    389 390 391
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum174 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum174 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum175 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum175 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum176 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum176 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨391, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133709) =
      [(389, 2), (390, 2), (391, 2)])

/-- Fully split scalar CSR row 133710, above 2707. -/
theorem row_133710 : ordinaryPi (FullData.A.row (133710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2707) := ⟨Elkies28.K28R001.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133710 : Fin 149155) 2707
    Elkies28.K28R001.datum177.translatedRoot Elkies28.K28R001.datum178.translatedRoot Elkies28.K28R001.datum179.translatedRoot
    Elkies28.K28R001.datum177.exponent Elkies28.K28R001.datum178.exponent Elkies28.K28R001.datum179.exponent
    Elkies28.K28R001.datum177.root Elkies28.K28R001.datum178.root Elkies28.K28R001.datum179.root
    392 393 394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum177 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum177 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum178 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum178 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum179 ∈ Elkies28.K28C001.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum179 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133710) =
      [(392, 2), (393, 2), (394, 2)])

/-- Fully split scalar CSR row 133711, above 2767. -/
theorem row_133711 : ordinaryPi (FullData.A.row (133711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2767) := ⟨Elkies28.K28R001.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133711 : Fin 149155) 2767
    Elkies28.K28R001.datum185.translatedRoot Elkies28.K28R001.datum186.translatedRoot Elkies28.K28R001.datum187.translatedRoot
    Elkies28.K28R001.datum185.exponent Elkies28.K28R001.datum186.exponent Elkies28.K28R001.datum187.exponent
    Elkies28.K28R001.datum185.root Elkies28.K28R001.datum186.root Elkies28.K28R001.datum187.root
    400 401 402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum185 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum185 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum186 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum186 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum187 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum187 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133711) =
      [(400, 2), (401, 2), (402, 2)])

/-- Fully split scalar CSR row 133712, above 2801. -/
theorem row_133712 : ordinaryPi (FullData.A.row (133712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2801) := ⟨Elkies28.K28R001.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133712 : Fin 149155) 2801
    Elkies28.K28R001.datum190.translatedRoot Elkies28.K28R001.datum191.translatedRoot Elkies28.K28R001.datum192.translatedRoot
    Elkies28.K28R001.datum190.exponent Elkies28.K28R001.datum191.exponent Elkies28.K28R001.datum192.exponent
    Elkies28.K28R001.datum190.root Elkies28.K28R001.datum191.root Elkies28.K28R001.datum192.root
    405 406 407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum190 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum190 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum191 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum191 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum192 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum192 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133712) =
      [(405, 2), (406, 2), (407, 2)])

/-- Fully split scalar CSR row 133713, above 2819. -/
theorem row_133713 : ordinaryPi (FullData.A.row (133713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2819) := ⟨Elkies28.K28R001.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133713 : Fin 149155) 2819
    Elkies28.K28R001.datum193.translatedRoot Elkies28.K28R001.datum194.translatedRoot Elkies28.K28R001.datum195.translatedRoot
    Elkies28.K28R001.datum193.exponent Elkies28.K28R001.datum194.exponent Elkies28.K28R001.datum195.exponent
    Elkies28.K28R001.datum193.root Elkies28.K28R001.datum194.root Elkies28.K28R001.datum195.root
    408 409 410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum193 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum193 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum194 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum194 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum195 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum195 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133713) =
      [(408, 2), (409, 2), (410, 2)])

/-- Fully split scalar CSR row 133714, above 2857. -/
theorem row_133714 : ordinaryPi (FullData.A.row (133714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2857) := ⟨Elkies28.K28R001.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133714 : Fin 149155) 2857
    Elkies28.K28R001.datum199.translatedRoot Elkies28.K28R002.datum000.translatedRoot Elkies28.K28R002.datum001.translatedRoot
    Elkies28.K28R001.datum199.exponent Elkies28.K28R002.datum000.exponent Elkies28.K28R002.datum001.exponent
    Elkies28.K28R001.datum199.root Elkies28.K28R002.datum000.root Elkies28.K28R002.datum001.root
    414 415 416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum199 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum199 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum000 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum000 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum001 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum001 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133714) =
      [(414, 2), (415, 2), (416, 2)])

/-- Fully split scalar CSR row 133715, above 2917. -/
theorem row_133715 : ordinaryPi (FullData.A.row (133715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2917) := ⟨Elkies28.K28R002.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133715 : Fin 149155) 2917
    Elkies28.K28R002.datum003.translatedRoot Elkies28.K28R002.datum004.translatedRoot Elkies28.K28R002.datum005.translatedRoot
    Elkies28.K28R002.datum003.exponent Elkies28.K28R002.datum004.exponent Elkies28.K28R002.datum005.exponent
    Elkies28.K28R002.datum003.root Elkies28.K28R002.datum004.root Elkies28.K28R002.datum005.root
    418 419 420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum003 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum003 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum004 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum004 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum005 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum005 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133715) =
      [(418, 2), (419, 2), (420, 2)])

/-- Fully split scalar CSR row 133716, above 2971. -/
theorem row_133716 : ordinaryPi (FullData.A.row (133716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 2971) := ⟨Elkies28.K28R002.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133716 : Fin 149155) 2971
    Elkies28.K28R002.datum010.translatedRoot Elkies28.K28R002.datum011.translatedRoot Elkies28.K28R002.datum012.translatedRoot
    Elkies28.K28R002.datum010.exponent Elkies28.K28R002.datum011.exponent Elkies28.K28R002.datum012.exponent
    Elkies28.K28R002.datum010.root Elkies28.K28R002.datum011.root Elkies28.K28R002.datum012.root
    425 426 427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum010 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum010 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum011 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum011 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum012 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum012 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133716) =
      [(425, 2), (426, 2), (427, 2)])

/-- Fully split scalar CSR row 133717, above 3023. -/
theorem row_133717 : ordinaryPi (FullData.A.row (133717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3023) := ⟨Elkies28.K28R002.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133717 : Fin 149155) 3023
    Elkies28.K28R002.datum016.translatedRoot Elkies28.K28R002.datum017.translatedRoot Elkies28.K28R002.datum018.translatedRoot
    Elkies28.K28R002.datum016.exponent Elkies28.K28R002.datum017.exponent Elkies28.K28R002.datum018.exponent
    Elkies28.K28R002.datum016.root Elkies28.K28R002.datum017.root Elkies28.K28R002.datum018.root
    431 432 433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum016 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum016 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum017 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum017 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum018 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum018 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133717) =
      [(431, 2), (432, 2), (433, 2)])

/-- Fully split scalar CSR row 133718, above 3137. -/
theorem row_133718 : ordinaryPi (FullData.A.row (133718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3137) := ⟨Elkies28.K28R002.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133718 : Fin 149155) 3137
    Elkies28.K28R002.datum025.translatedRoot Elkies28.K28R002.datum026.translatedRoot Elkies28.K28R002.datum027.translatedRoot
    Elkies28.K28R002.datum025.exponent Elkies28.K28R002.datum026.exponent Elkies28.K28R002.datum027.exponent
    Elkies28.K28R002.datum025.root Elkies28.K28R002.datum026.root Elkies28.K28R002.datum027.root
    440 441 442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum025 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum025 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum026 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum026 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum027 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum027 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133718) =
      [(440, 2), (441, 2), (442, 2)])

/-- Fully split scalar CSR row 133719, above 3169. -/
theorem row_133719 : ordinaryPi (FullData.A.row (133719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3169) := ⟨Elkies28.K28R002.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133719 : Fin 149155) 3169
    Elkies28.K28R002.datum030.translatedRoot Elkies28.K28R002.datum031.translatedRoot Elkies28.K28R002.datum032.translatedRoot
    Elkies28.K28R002.datum030.exponent Elkies28.K28R002.datum031.exponent Elkies28.K28R002.datum032.exponent
    Elkies28.K28R002.datum030.root Elkies28.K28R002.datum031.root Elkies28.K28R002.datum032.root
    445 446 447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum030 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum030 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum031 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum031 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum032 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum032 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133719) =
      [(445, 2), (446, 2), (447, 2)])

/-- Fully split scalar CSR row 133720, above 3191. -/
theorem row_133720 : ordinaryPi (FullData.A.row (133720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3191) := ⟨Elkies28.K28R002.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133720 : Fin 149155) 3191
    Elkies28.K28R002.datum033.translatedRoot Elkies28.K28R002.datum034.translatedRoot Elkies28.K28R002.datum035.translatedRoot
    Elkies28.K28R002.datum033.exponent Elkies28.K28R002.datum034.exponent Elkies28.K28R002.datum035.exponent
    Elkies28.K28R002.datum033.root Elkies28.K28R002.datum034.root Elkies28.K28R002.datum035.root
    448 449 450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum033 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum033 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum034 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum034 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum035 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum035 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133720) =
      [(448, 2), (449, 2), (450, 2)])

/-- Fully split scalar CSR row 133721, above 3257. -/
theorem row_133721 : ordinaryPi (FullData.A.row (133721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3257) := ⟨Elkies28.K28R002.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133721 : Fin 149155) 3257
    Elkies28.K28R002.datum041.translatedRoot Elkies28.K28R002.datum042.translatedRoot Elkies28.K28R002.datum043.translatedRoot
    Elkies28.K28R002.datum041.exponent Elkies28.K28R002.datum042.exponent Elkies28.K28R002.datum043.exponent
    Elkies28.K28R002.datum041.root Elkies28.K28R002.datum042.root Elkies28.K28R002.datum043.root
    456 457 458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum041 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum041 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum042 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum042 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum043 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum043 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133721) =
      [(456, 2), (457, 2), (458, 2)])

/-- Fully split scalar CSR row 133722, above 3331. -/
theorem row_133722 : ordinaryPi (FullData.A.row (133722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3331) := ⟨Elkies28.K28R002.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133722 : Fin 149155) 3331
    Elkies28.K28R002.datum047.translatedRoot Elkies28.K28R002.datum048.translatedRoot Elkies28.K28R002.datum049.translatedRoot
    Elkies28.K28R002.datum047.exponent Elkies28.K28R002.datum048.exponent Elkies28.K28R002.datum049.exponent
    Elkies28.K28R002.datum047.root Elkies28.K28R002.datum048.root Elkies28.K28R002.datum049.root
    462 463 464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum047 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum047 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum048 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum048 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum049 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum049 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133722) =
      [(462, 2), (463, 2), (464, 2)])

/-- Fully split scalar CSR row 133723, above 3407. -/
theorem row_133723 : ordinaryPi (FullData.A.row (133723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3407) := ⟨Elkies28.K28R002.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133723 : Fin 149155) 3407
    Elkies28.K28R002.datum057.translatedRoot Elkies28.K28R002.datum058.translatedRoot Elkies28.K28R002.datum059.translatedRoot
    Elkies28.K28R002.datum057.exponent Elkies28.K28R002.datum058.exponent Elkies28.K28R002.datum059.exponent
    Elkies28.K28R002.datum057.root Elkies28.K28R002.datum058.root Elkies28.K28R002.datum059.root
    472 473 474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum057 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum057 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum058 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum058 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum059 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum059 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133723) =
      [(472, 2), (473, 2), (474, 2)])

/-- Fully split scalar CSR row 133724, above 3607. -/
theorem row_133724 : ordinaryPi (FullData.A.row (133724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3607) := ⟨Elkies28.K28R002.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133724 : Fin 149155) 3607
    Elkies28.K28R002.datum073.translatedRoot Elkies28.K28R002.datum074.translatedRoot Elkies28.K28R002.datum075.translatedRoot
    Elkies28.K28R002.datum073.exponent Elkies28.K28R002.datum074.exponent Elkies28.K28R002.datum075.exponent
    Elkies28.K28R002.datum073.root Elkies28.K28R002.datum074.root Elkies28.K28R002.datum075.root
    488 489 490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum073 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum073 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum074 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum074 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum075 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum075 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133724) =
      [(488, 2), (489, 2), (490, 2)])

/-- Fully split scalar CSR row 133725, above 3623. -/
theorem row_133725 : ordinaryPi (FullData.A.row (133725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3623) := ⟨Elkies28.K28R002.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133725 : Fin 149155) 3623
    Elkies28.K28R002.datum077.translatedRoot Elkies28.K28R002.datum078.translatedRoot Elkies28.K28R002.datum079.translatedRoot
    Elkies28.K28R002.datum077.exponent Elkies28.K28R002.datum078.exponent Elkies28.K28R002.datum079.exponent
    Elkies28.K28R002.datum077.root Elkies28.K28R002.datum078.root Elkies28.K28R002.datum079.root
    492 493 494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum077 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum077 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum078 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum078 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum079 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum079 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133725) =
      [(492, 2), (493, 2), (494, 2)])

/-- Fully split scalar CSR row 133726, above 3643. -/
theorem row_133726 : ordinaryPi (FullData.A.row (133726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3643) := ⟨Elkies28.K28R002.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133726 : Fin 149155) 3643
    Elkies28.K28R002.datum081.translatedRoot Elkies28.K28R002.datum082.translatedRoot Elkies28.K28R002.datum083.translatedRoot
    Elkies28.K28R002.datum081.exponent Elkies28.K28R002.datum082.exponent Elkies28.K28R002.datum083.exponent
    Elkies28.K28R002.datum081.root Elkies28.K28R002.datum082.root Elkies28.K28R002.datum083.root
    496 497 498
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum081 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum081 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum082 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum082 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum083 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum083 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨498, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133726) =
      [(496, 2), (497, 2), (498, 2)])

/-- Fully split scalar CSR row 133727, above 3659. -/
theorem row_133727 : ordinaryPi (FullData.A.row (133727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3659) := ⟨Elkies28.K28R002.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133727 : Fin 149155) 3659
    Elkies28.K28R002.datum084.translatedRoot Elkies28.K28R002.datum085.translatedRoot Elkies28.K28R002.datum086.translatedRoot
    Elkies28.K28R002.datum084.exponent Elkies28.K28R002.datum085.exponent Elkies28.K28R002.datum086.exponent
    Elkies28.K28R002.datum084.root Elkies28.K28R002.datum085.root Elkies28.K28R002.datum086.root
    499 500 501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum084 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum084 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum085 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum085 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum086 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum086 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133727) =
      [(499, 2), (500, 2), (501, 2)])

/-- Fully split scalar CSR row 133728, above 3677. -/
theorem row_133728 : ordinaryPi (FullData.A.row (133728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3677) := ⟨Elkies28.K28R002.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133728 : Fin 149155) 3677
    Elkies28.K28R002.datum089.translatedRoot Elkies28.K28R002.datum090.translatedRoot Elkies28.K28R002.datum091.translatedRoot
    Elkies28.K28R002.datum089.exponent Elkies28.K28R002.datum090.exponent Elkies28.K28R002.datum091.exponent
    Elkies28.K28R002.datum089.root Elkies28.K28R002.datum090.root Elkies28.K28R002.datum091.root
    504 505 506
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum089 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum089 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum090 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum090 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum091 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum091 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨506, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133728) =
      [(504, 2), (505, 2), (506, 2)])

/-- Fully split scalar CSR row 133729, above 3739. -/
theorem row_133729 : ordinaryPi (FullData.A.row (133729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3739) := ⟨Elkies28.K28R002.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133729 : Fin 149155) 3739
    Elkies28.K28R002.datum098.translatedRoot Elkies28.K28R002.datum099.translatedRoot Elkies28.K28R002.datum100.translatedRoot
    Elkies28.K28R002.datum098.exponent Elkies28.K28R002.datum099.exponent Elkies28.K28R002.datum100.exponent
    Elkies28.K28R002.datum098.root Elkies28.K28R002.datum099.root Elkies28.K28R002.datum100.root
    513 514 515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum098 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum098 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum099 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum099 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum100 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum100 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133729) =
      [(513, 2), (514, 2), (515, 2)])

/-- Fully split scalar CSR row 133730, above 3761. -/
theorem row_133730 : ordinaryPi (FullData.A.row (133730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3761) := ⟨Elkies28.K28R002.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133730 : Fin 149155) 3761
    Elkies28.K28R002.datum101.translatedRoot Elkies28.K28R002.datum102.translatedRoot Elkies28.K28R002.datum103.translatedRoot
    Elkies28.K28R002.datum101.exponent Elkies28.K28R002.datum102.exponent Elkies28.K28R002.datum103.exponent
    Elkies28.K28R002.datum101.root Elkies28.K28R002.datum102.root Elkies28.K28R002.datum103.root
    516 517 518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum101 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum101 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum102 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum102 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum103 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum103 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133730) =
      [(516, 2), (517, 2), (518, 2)])

/-- Fully split scalar CSR row 133731, above 3797. -/
theorem row_133731 : ordinaryPi (FullData.A.row (133731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3797) := ⟨Elkies28.K28R002.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133731 : Fin 149155) 3797
    Elkies28.K28R002.datum104.translatedRoot Elkies28.K28R002.datum105.translatedRoot Elkies28.K28R002.datum106.translatedRoot
    Elkies28.K28R002.datum104.exponent Elkies28.K28R002.datum105.exponent Elkies28.K28R002.datum106.exponent
    Elkies28.K28R002.datum104.root Elkies28.K28R002.datum105.root Elkies28.K28R002.datum106.root
    519 520 521
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum104 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum104 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum105 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum105 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum106 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum106 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨521, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133731) =
      [(519, 2), (520, 2), (521, 2)])

/-- Fully split scalar CSR row 133732, above 3889. -/
theorem row_133732 : ordinaryPi (FullData.A.row (133732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3889) := ⟨Elkies28.K28R002.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133732 : Fin 149155) 3889
    Elkies28.K28R002.datum113.translatedRoot Elkies28.K28R002.datum114.translatedRoot Elkies28.K28R002.datum115.translatedRoot
    Elkies28.K28R002.datum113.exponent Elkies28.K28R002.datum114.exponent Elkies28.K28R002.datum115.exponent
    Elkies28.K28R002.datum113.root Elkies28.K28R002.datum114.root Elkies28.K28R002.datum115.root
    528 529 530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum113 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum113 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum114 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum114 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum115 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum115 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133732) =
      [(528, 2), (529, 2), (530, 2)])

/-- Fully split scalar CSR row 133733, above 3931. -/
theorem row_133733 : ordinaryPi (FullData.A.row (133733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3931) := ⟨Elkies28.K28R002.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133733 : Fin 149155) 3931
    Elkies28.K28R002.datum118.translatedRoot Elkies28.K28R002.datum119.translatedRoot Elkies28.K28R002.datum120.translatedRoot
    Elkies28.K28R002.datum118.exponent Elkies28.K28R002.datum119.exponent Elkies28.K28R002.datum120.exponent
    Elkies28.K28R002.datum118.root Elkies28.K28R002.datum119.root Elkies28.K28R002.datum120.root
    533 534 535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum118 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum118 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum119 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum119 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum120 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum120 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133733) =
      [(533, 2), (534, 2), (535, 2)])

/-- Fully split scalar CSR row 133734, above 3989. -/
theorem row_133734 : ordinaryPi (FullData.A.row (133734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 3989) := ⟨Elkies28.K28R002.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133734 : Fin 149155) 3989
    Elkies28.K28R002.datum122.translatedRoot Elkies28.K28R002.datum123.translatedRoot Elkies28.K28R002.datum124.translatedRoot
    Elkies28.K28R002.datum122.exponent Elkies28.K28R002.datum123.exponent Elkies28.K28R002.datum124.exponent
    Elkies28.K28R002.datum122.root Elkies28.K28R002.datum123.root Elkies28.K28R002.datum124.root
    537 538 539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum122 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum122 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum123 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum123 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum124 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum124 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133734) =
      [(537, 2), (538, 2), (539, 2)])

/-- Fully split scalar CSR row 133735, above 4027. -/
theorem row_133735 : ordinaryPi (FullData.A.row (133735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 4027) := ⟨Elkies28.K28R002.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133735 : Fin 149155) 4027
    Elkies28.K28R002.datum130.translatedRoot Elkies28.K28R002.datum131.translatedRoot Elkies28.K28R002.datum132.translatedRoot
    Elkies28.K28R002.datum130.exponent Elkies28.K28R002.datum131.exponent Elkies28.K28R002.datum132.exponent
    Elkies28.K28R002.datum130.root Elkies28.K28R002.datum131.root Elkies28.K28R002.datum132.root
    545 546 547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum130 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum130 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum131 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum131 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum132 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum132 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133735) =
      [(545, 2), (546, 2), (547, 2)])

/-- Fully split scalar CSR row 133736, above 4129. -/
theorem row_133736 : ordinaryPi (FullData.A.row (133736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 4129) := ⟨Elkies28.K28R002.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133736 : Fin 149155) 4129
    Elkies28.K28R002.datum141.translatedRoot Elkies28.K28R002.datum142.translatedRoot Elkies28.K28R002.datum143.translatedRoot
    Elkies28.K28R002.datum141.exponent Elkies28.K28R002.datum142.exponent Elkies28.K28R002.datum143.exponent
    Elkies28.K28R002.datum141.root Elkies28.K28R002.datum142.root Elkies28.K28R002.datum143.root
    556 557 558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum141 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum141 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum142 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum142 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum143 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum143 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133736) =
      [(556, 2), (557, 2), (558, 2)])

/-- Fully split scalar CSR row 133737, above 4159. -/
theorem row_133737 : ordinaryPi (FullData.A.row (133737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 4159) := ⟨Elkies28.K28R002.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133737 : Fin 149155) 4159
    Elkies28.K28R002.datum148.translatedRoot Elkies28.K28R002.datum149.translatedRoot Elkies28.K28R002.datum150.translatedRoot
    Elkies28.K28R002.datum148.exponent Elkies28.K28R002.datum149.exponent Elkies28.K28R002.datum150.exponent
    Elkies28.K28R002.datum148.root Elkies28.K28R002.datum149.root Elkies28.K28R002.datum150.root
    563 564 565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum148 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum148 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum149 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum149 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum150 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum150 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133737) =
      [(563, 2), (564, 2), (565, 2)])

/-- Fully split scalar CSR row 133738, above 4217. -/
theorem row_133738 : ordinaryPi (FullData.A.row (133738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 4217) := ⟨Elkies28.K28R002.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133738 : Fin 149155) 4217
    Elkies28.K28R002.datum153.translatedRoot Elkies28.K28R002.datum154.translatedRoot Elkies28.K28R002.datum155.translatedRoot
    Elkies28.K28R002.datum153.exponent Elkies28.K28R002.datum154.exponent Elkies28.K28R002.datum155.exponent
    Elkies28.K28R002.datum153.root Elkies28.K28R002.datum154.root Elkies28.K28R002.datum155.root
    568 569 570
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum153 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum153 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum154 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum154 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum155 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum155 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨570, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133738) =
      [(568, 2), (569, 2), (570, 2)])

/-- Fully split scalar CSR row 133739, above 4337. -/
theorem row_133739 : ordinaryPi (FullData.A.row (133739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 4337) := ⟨Elkies28.K28R002.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133739 : Fin 149155) 4337
    Elkies28.K28R002.datum163.translatedRoot Elkies28.K28R002.datum164.translatedRoot Elkies28.K28R002.datum165.translatedRoot
    Elkies28.K28R002.datum163.exponent Elkies28.K28R002.datum164.exponent Elkies28.K28R002.datum165.exponent
    Elkies28.K28R002.datum163.root Elkies28.K28R002.datum164.root Elkies28.K28R002.datum165.root
    578 579 580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum163 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum163 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum164 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum164 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum165 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum165 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133739) =
      [(578, 2), (579, 2), (580, 2)])

/-- Fully split scalar CSR row 133740, above 4409. -/
theorem row_133740 : ordinaryPi (FullData.A.row (133740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 4409) := ⟨Elkies28.K28R002.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133740 : Fin 149155) 4409
    Elkies28.K28R002.datum173.translatedRoot Elkies28.K28R002.datum174.translatedRoot Elkies28.K28R002.datum175.translatedRoot
    Elkies28.K28R002.datum173.exponent Elkies28.K28R002.datum174.exponent Elkies28.K28R002.datum175.exponent
    Elkies28.K28R002.datum173.root Elkies28.K28R002.datum174.root Elkies28.K28R002.datum175.root
    588 589 590
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum173 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum173 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum174 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum174 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum175 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum175 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨590, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133740) =
      [(588, 2), (589, 2), (590, 2)])

/-- Fully split scalar CSR row 133741, above 4451. -/
theorem row_133741 : ordinaryPi (FullData.A.row (133741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 4451) := ⟨Elkies28.K28R002.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133741 : Fin 149155) 4451
    Elkies28.K28R002.datum178.translatedRoot Elkies28.K28R002.datum179.translatedRoot Elkies28.K28R002.datum180.translatedRoot
    Elkies28.K28R002.datum178.exponent Elkies28.K28R002.datum179.exponent Elkies28.K28R002.datum180.exponent
    Elkies28.K28R002.datum178.root Elkies28.K28R002.datum179.root Elkies28.K28R002.datum180.root
    593 594 595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum178 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum178 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum179 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum179 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum180 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum180 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133741) =
      [(593, 2), (594, 2), (595, 2)])

/-- Fully split scalar CSR row 133742, above 4493. -/
theorem row_133742 : ordinaryPi (FullData.A.row (133742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 4493) := ⟨Elkies28.K28R002.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133742 : Fin 149155) 4493
    Elkies28.K28R002.datum183.translatedRoot Elkies28.K28R002.datum184.translatedRoot Elkies28.K28R002.datum185.translatedRoot
    Elkies28.K28R002.datum183.exponent Elkies28.K28R002.datum184.exponent Elkies28.K28R002.datum185.exponent
    Elkies28.K28R002.datum183.root Elkies28.K28R002.datum184.root Elkies28.K28R002.datum185.root
    598 599 600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum183 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum183 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum184 ∈ Elkies28.K28C002.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum184 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum185 ∈ Elkies28.K28C003.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum185 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133742) =
      [(598, 2), (599, 2), (600, 2)])

/-- Fully split scalar CSR row 133743, above 4513. -/
theorem row_133743 : ordinaryPi (FullData.A.row (133743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 4513) := ⟨Elkies28.K28R002.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133743 : Fin 149155) 4513
    Elkies28.K28R002.datum187.translatedRoot Elkies28.K28R002.datum188.translatedRoot Elkies28.K28R002.datum189.translatedRoot
    Elkies28.K28R002.datum187.exponent Elkies28.K28R002.datum188.exponent Elkies28.K28R002.datum189.exponent
    Elkies28.K28R002.datum187.root Elkies28.K28R002.datum188.root Elkies28.K28R002.datum189.root
    602 603 604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum187 ∈ Elkies28.K28C003.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum187 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum188 ∈ Elkies28.K28C003.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum188 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum189 ∈ Elkies28.K28C003.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum189 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133743) =
      [(602, 2), (603, 2), (604, 2)])

/-- Fully split scalar CSR row 133744, above 4517. -/
theorem row_133744 : ordinaryPi (FullData.A.row (133744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 4517) := ⟨Elkies28.K28R002.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133744 : Fin 149155) 4517
    Elkies28.K28R002.datum190.translatedRoot Elkies28.K28R002.datum191.translatedRoot Elkies28.K28R002.datum192.translatedRoot
    Elkies28.K28R002.datum190.exponent Elkies28.K28R002.datum191.exponent Elkies28.K28R002.datum192.exponent
    Elkies28.K28R002.datum190.root Elkies28.K28R002.datum191.root Elkies28.K28R002.datum192.root
    605 606 607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum190 ∈ Elkies28.K28C003.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum190 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum191 ∈ Elkies28.K28C003.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum191 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum192 ∈ Elkies28.K28C003.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum192 ∈ Elkies28.K28T00N000.rawData := by
        rw [Elkies28.K28T00N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133744) =
      [(605, 2), (606, 2), (607, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
