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
/-- Fully split scalar CSR row 144346, above 806369. -/
theorem row_144346 : ordinaryPi (FullData.A.row (144346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 806369) := ⟨Elkies28.K28Z016.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144346 : Fin 149155) 806369
    Elkies28.K28Z016.datum803.translatedRoot Elkies28.K28Z016.datum804.translatedRoot Elkies28.K28Z016.datum805.translatedRoot
    Elkies28.K28Z016.datum803.exponent Elkies28.K28Z016.datum804.exponent Elkies28.K28Z016.datum805.exponent
    Elkies28.K28Z016.datum803.root Elkies28.K28Z016.datum804.root Elkies28.K28Z016.datum805.root
    64220 64221 64222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum803 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum803 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum803 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum804 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum804 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum804 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum805 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum805 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum805 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144346) =
      [(64220, 2), (64221, 2), (64222, 2)])

/-- Fully split scalar CSR row 144347, above 806543. -/
theorem row_144347 : ordinaryPi (FullData.A.row (144347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 806543) := ⟨Elkies28.K28Z016.datum814.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144347 : Fin 149155) 806543
    Elkies28.K28Z016.datum814.translatedRoot Elkies28.K28Z016.datum815.translatedRoot Elkies28.K28Z016.datum816.translatedRoot
    Elkies28.K28Z016.datum814.exponent Elkies28.K28Z016.datum815.exponent Elkies28.K28Z016.datum816.exponent
    Elkies28.K28Z016.datum814.root Elkies28.K28Z016.datum815.root Elkies28.K28Z016.datum816.root
    64231 64232 64233
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum814 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum814 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum814 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum815 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum815 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum815 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum816 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum816 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum816 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64233, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144347) =
      [(64231, 2), (64232, 2), (64233, 2)])

/-- Fully split scalar CSR row 144348, above 806761. -/
theorem row_144348 : ordinaryPi (FullData.A.row (144348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 806761) := ⟨Elkies28.K28Z016.datum824.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144348 : Fin 149155) 806761
    Elkies28.K28Z016.datum824.translatedRoot Elkies28.K28Z016.datum825.translatedRoot Elkies28.K28Z016.datum826.translatedRoot
    Elkies28.K28Z016.datum824.exponent Elkies28.K28Z016.datum825.exponent Elkies28.K28Z016.datum826.exponent
    Elkies28.K28Z016.datum824.root Elkies28.K28Z016.datum825.root Elkies28.K28Z016.datum826.root
    64241 64242 64243
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum824 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum824 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum824 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum825 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum825 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum825 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum826 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum826 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum826 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64243, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144348) =
      [(64241, 2), (64242, 2), (64243, 2)])

/-- Fully split scalar CSR row 144349, above 806807. -/
theorem row_144349 : ordinaryPi (FullData.A.row (144349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 806807) := ⟨Elkies28.K28Z016.datum831.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144349 : Fin 149155) 806807
    Elkies28.K28Z016.datum831.translatedRoot Elkies28.K28Z016.datum832.translatedRoot Elkies28.K28Z016.datum833.translatedRoot
    Elkies28.K28Z016.datum831.exponent Elkies28.K28Z016.datum832.exponent Elkies28.K28Z016.datum833.exponent
    Elkies28.K28Z016.datum831.root Elkies28.K28Z016.datum832.root Elkies28.K28Z016.datum833.root
    64248 64249 64250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum831 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum831 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum831 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum832 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum832 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum832 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum833 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum833 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum833 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144349) =
      [(64248, 2), (64249, 2), (64250, 2)])

/-- Fully split scalar CSR row 144350, above 806893. -/
theorem row_144350 : ordinaryPi (FullData.A.row (144350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 806893) := ⟨Elkies28.K28Z016.datum836.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144350 : Fin 149155) 806893
    Elkies28.K28Z016.datum836.translatedRoot Elkies28.K28Z016.datum837.translatedRoot Elkies28.K28Z016.datum838.translatedRoot
    Elkies28.K28Z016.datum836.exponent Elkies28.K28Z016.datum837.exponent Elkies28.K28Z016.datum838.exponent
    Elkies28.K28Z016.datum836.root Elkies28.K28Z016.datum837.root Elkies28.K28Z016.datum838.root
    64253 64254 64255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum836 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum836 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum836 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum837 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum837 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum837 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum838 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum838 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum838 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144350) =
      [(64253, 2), (64254, 2), (64255, 2)])

/-- Fully split scalar CSR row 144351, above 806951. -/
theorem row_144351 : ordinaryPi (FullData.A.row (144351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 806951) := ⟨Elkies28.K28Z016.datum843.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144351 : Fin 149155) 806951
    Elkies28.K28Z016.datum843.translatedRoot Elkies28.K28Z016.datum844.translatedRoot Elkies28.K28Z016.datum845.translatedRoot
    Elkies28.K28Z016.datum843.exponent Elkies28.K28Z016.datum844.exponent Elkies28.K28Z016.datum845.exponent
    Elkies28.K28Z016.datum843.root Elkies28.K28Z016.datum844.root Elkies28.K28Z016.datum845.root
    64260 64261 64262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum843 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum843 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum843 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum844 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum844 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum844 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum845 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum845 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum845 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144351) =
      [(64260, 2), (64261, 2), (64262, 2)])

/-- Fully split scalar CSR row 144352, above 807011. -/
theorem row_144352 : ordinaryPi (FullData.A.row (144352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 807011) := ⟨Elkies28.K28Z016.datum846.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144352 : Fin 149155) 807011
    Elkies28.K28Z016.datum846.translatedRoot Elkies28.K28Z016.datum847.translatedRoot Elkies28.K28Z016.datum848.translatedRoot
    Elkies28.K28Z016.datum846.exponent Elkies28.K28Z016.datum847.exponent Elkies28.K28Z016.datum848.exponent
    Elkies28.K28Z016.datum846.root Elkies28.K28Z016.datum847.root Elkies28.K28Z016.datum848.root
    64263 64264 64265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum846 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum846 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum846 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum847 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum847 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum847 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum848 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum848 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum848 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144352) =
      [(64263, 2), (64264, 2), (64265, 2)])

/-- Fully split scalar CSR row 144353, above 807077. -/
theorem row_144353 : ordinaryPi (FullData.A.row (144353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 807077) := ⟨Elkies28.K28Z016.datum850.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144353 : Fin 149155) 807077
    Elkies28.K28Z016.datum850.translatedRoot Elkies28.K28Z016.datum851.translatedRoot Elkies28.K28Z016.datum852.translatedRoot
    Elkies28.K28Z016.datum850.exponent Elkies28.K28Z016.datum851.exponent Elkies28.K28Z016.datum852.exponent
    Elkies28.K28Z016.datum850.root Elkies28.K28Z016.datum851.root Elkies28.K28Z016.datum852.root
    64267 64268 64269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum850 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum850 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum850 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum851 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum851 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum851 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum852 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum852 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum852 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144353) =
      [(64267, 2), (64268, 2), (64269, 2)])

/-- Fully split scalar CSR row 144354, above 807181. -/
theorem row_144354 : ordinaryPi (FullData.A.row (144354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 807181) := ⟨Elkies28.K28Z016.datum858.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144354 : Fin 149155) 807181
    Elkies28.K28Z016.datum858.translatedRoot Elkies28.K28Z016.datum859.translatedRoot Elkies28.K28Z016.datum860.translatedRoot
    Elkies28.K28Z016.datum858.exponent Elkies28.K28Z016.datum859.exponent Elkies28.K28Z016.datum860.exponent
    Elkies28.K28Z016.datum858.root Elkies28.K28Z016.datum859.root Elkies28.K28Z016.datum860.root
    64275 64276 64277
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum858 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum858 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum858 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum859 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum859 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum859 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum860 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum860 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum860 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64277, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144354) =
      [(64275, 2), (64276, 2), (64277, 2)])

/-- Fully split scalar CSR row 144355, above 807379. -/
theorem row_144355 : ordinaryPi (FullData.A.row (144355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 807379) := ⟨Elkies28.K28Z016.datum867.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144355 : Fin 149155) 807379
    Elkies28.K28Z016.datum867.translatedRoot Elkies28.K28Z016.datum868.translatedRoot Elkies28.K28Z016.datum869.translatedRoot
    Elkies28.K28Z016.datum867.exponent Elkies28.K28Z016.datum868.exponent Elkies28.K28Z016.datum869.exponent
    Elkies28.K28Z016.datum867.root Elkies28.K28Z016.datum868.root Elkies28.K28Z016.datum869.root
    64284 64285 64286
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum867 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum867 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum867 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum868 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum868 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum868 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum869 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum869 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum869 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64286, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144355) =
      [(64284, 2), (64285, 2), (64286, 2)])

/-- Fully split scalar CSR row 144356, above 807539. -/
theorem row_144356 : ordinaryPi (FullData.A.row (144356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 807539) := ⟨Elkies28.K28Z016.datum879.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144356 : Fin 149155) 807539
    Elkies28.K28Z016.datum879.translatedRoot Elkies28.K28Z016.datum880.translatedRoot Elkies28.K28Z016.datum881.translatedRoot
    Elkies28.K28Z016.datum879.exponent Elkies28.K28Z016.datum880.exponent Elkies28.K28Z016.datum881.exponent
    Elkies28.K28Z016.datum879.root Elkies28.K28Z016.datum880.root Elkies28.K28Z016.datum881.root
    64296 64297 64298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum879 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum879 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum879 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum880 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum880 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum880 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum881 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum881 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum881 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144356) =
      [(64296, 2), (64297, 2), (64298, 2)])

/-- Fully split scalar CSR row 144357, above 807731. -/
theorem row_144357 : ordinaryPi (FullData.A.row (144357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 807731) := ⟨Elkies28.K28Z016.datum890.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144357 : Fin 149155) 807731
    Elkies28.K28Z016.datum890.translatedRoot Elkies28.K28Z016.datum891.translatedRoot Elkies28.K28Z016.datum892.translatedRoot
    Elkies28.K28Z016.datum890.exponent Elkies28.K28Z016.datum891.exponent Elkies28.K28Z016.datum892.exponent
    Elkies28.K28Z016.datum890.root Elkies28.K28Z016.datum891.root Elkies28.K28Z016.datum892.root
    64307 64308 64309
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum890 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum890 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum890 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum891 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum891 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum891 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum892 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum892 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum892 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64309, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144357) =
      [(64307, 2), (64308, 2), (64309, 2)])

/-- Fully split scalar CSR row 144358, above 807757. -/
theorem row_144358 : ordinaryPi (FullData.A.row (144358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 807757) := ⟨Elkies28.K28Z016.datum895.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144358 : Fin 149155) 807757
    Elkies28.K28Z016.datum895.translatedRoot Elkies28.K28Z016.datum896.translatedRoot Elkies28.K28Z016.datum897.translatedRoot
    Elkies28.K28Z016.datum895.exponent Elkies28.K28Z016.datum896.exponent Elkies28.K28Z016.datum897.exponent
    Elkies28.K28Z016.datum895.root Elkies28.K28Z016.datum896.root Elkies28.K28Z016.datum897.root
    64312 64313 64314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum895 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum895 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum895 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum896 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum896 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum896 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum897 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum897 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum897 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144358) =
      [(64312, 2), (64313, 2), (64314, 2)])

/-- Fully split scalar CSR row 144359, above 807809. -/
theorem row_144359 : ordinaryPi (FullData.A.row (144359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 807809) := ⟨Elkies28.K28Z016.datum899.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144359 : Fin 149155) 807809
    Elkies28.K28Z016.datum899.translatedRoot Elkies28.K28Z016.datum900.translatedRoot Elkies28.K28Z016.datum901.translatedRoot
    Elkies28.K28Z016.datum899.exponent Elkies28.K28Z016.datum900.exponent Elkies28.K28Z016.datum901.exponent
    Elkies28.K28Z016.datum899.root Elkies28.K28Z016.datum900.root Elkies28.K28Z016.datum901.root
    64316 64317 64318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum899 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum899 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum899 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum900 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum900 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum900 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum901 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum901 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum901 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144359) =
      [(64316, 2), (64317, 2), (64318, 2)])

/-- Fully split scalar CSR row 144360, above 807949. -/
theorem row_144360 : ordinaryPi (FullData.A.row (144360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 807949) := ⟨Elkies28.K28Z016.datum906.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144360 : Fin 149155) 807949
    Elkies28.K28Z016.datum906.translatedRoot Elkies28.K28Z016.datum907.translatedRoot Elkies28.K28Z016.datum908.translatedRoot
    Elkies28.K28Z016.datum906.exponent Elkies28.K28Z016.datum907.exponent Elkies28.K28Z016.datum908.exponent
    Elkies28.K28Z016.datum906.root Elkies28.K28Z016.datum907.root Elkies28.K28Z016.datum908.root
    64323 64324 64325
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum906 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum906 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum906 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum907 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum907 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum907 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum908 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum908 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum908 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64325, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144360) =
      [(64323, 2), (64324, 2), (64325, 2)])

/-- Fully split scalar CSR row 144361, above 807997. -/
theorem row_144361 : ordinaryPi (FullData.A.row (144361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 807997) := ⟨Elkies28.K28Z016.datum910.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144361 : Fin 149155) 807997
    Elkies28.K28Z016.datum910.translatedRoot Elkies28.K28Z016.datum911.translatedRoot Elkies28.K28Z016.datum912.translatedRoot
    Elkies28.K28Z016.datum910.exponent Elkies28.K28Z016.datum911.exponent Elkies28.K28Z016.datum912.exponent
    Elkies28.K28Z016.datum910.root Elkies28.K28Z016.datum911.root Elkies28.K28Z016.datum912.root
    64327 64328 64329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum910 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum910 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum910 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum911 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum911 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum911 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum912 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum912 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum912 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144361) =
      [(64327, 2), (64328, 2), (64329, 2)])

/-- Fully split scalar CSR row 144362, above 808021. -/
theorem row_144362 : ordinaryPi (FullData.A.row (144362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 808021) := ⟨Elkies28.K28Z016.datum913.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144362 : Fin 149155) 808021
    Elkies28.K28Z016.datum913.translatedRoot Elkies28.K28Z016.datum914.translatedRoot Elkies28.K28Z016.datum915.translatedRoot
    Elkies28.K28Z016.datum913.exponent Elkies28.K28Z016.datum914.exponent Elkies28.K28Z016.datum915.exponent
    Elkies28.K28Z016.datum913.root Elkies28.K28Z016.datum914.root Elkies28.K28Z016.datum915.root
    64330 64331 64332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum913 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum913 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum913 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum914 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum914 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum914 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum915 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum915 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum915 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144362) =
      [(64330, 2), (64331, 2), (64332, 2)])

/-- Fully split scalar CSR row 144363, above 808039. -/
theorem row_144363 : ordinaryPi (FullData.A.row (144363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 808039) := ⟨Elkies28.K28Z016.datum916.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144363 : Fin 149155) 808039
    Elkies28.K28Z016.datum916.translatedRoot Elkies28.K28Z016.datum917.translatedRoot Elkies28.K28Z016.datum918.translatedRoot
    Elkies28.K28Z016.datum916.exponent Elkies28.K28Z016.datum917.exponent Elkies28.K28Z016.datum918.exponent
    Elkies28.K28Z016.datum916.root Elkies28.K28Z016.datum917.root Elkies28.K28Z016.datum918.root
    64333 64334 64335
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum916 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum916 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum916 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum917 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum917 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum917 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum918 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum918 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum918 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64335, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144363) =
      [(64333, 2), (64334, 2), (64335, 2)])

/-- Fully split scalar CSR row 144364, above 808147. -/
theorem row_144364 : ordinaryPi (FullData.A.row (144364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 808147) := ⟨Elkies28.K28Z016.datum921.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144364 : Fin 149155) 808147
    Elkies28.K28Z016.datum921.translatedRoot Elkies28.K28Z016.datum922.translatedRoot Elkies28.K28Z016.datum923.translatedRoot
    Elkies28.K28Z016.datum921.exponent Elkies28.K28Z016.datum922.exponent Elkies28.K28Z016.datum923.exponent
    Elkies28.K28Z016.datum921.root Elkies28.K28Z016.datum922.root Elkies28.K28Z016.datum923.root
    64338 64339 64340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum921 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum921 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum921 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum922 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum922 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum922 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum923 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum923 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum923 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144364) =
      [(64338, 2), (64339, 2), (64340, 2)])

/-- Fully split scalar CSR row 144365, above 808351. -/
theorem row_144365 : ordinaryPi (FullData.A.row (144365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 808351) := ⟨Elkies28.K28Z016.datum930.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144365 : Fin 149155) 808351
    Elkies28.K28Z016.datum930.translatedRoot Elkies28.K28Z016.datum931.translatedRoot Elkies28.K28Z016.datum932.translatedRoot
    Elkies28.K28Z016.datum930.exponent Elkies28.K28Z016.datum931.exponent Elkies28.K28Z016.datum932.exponent
    Elkies28.K28Z016.datum930.root Elkies28.K28Z016.datum931.root Elkies28.K28Z016.datum932.root
    64347 64348 64349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum930 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum930 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum930 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum931 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum931 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum931 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum932 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum932 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum932 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144365) =
      [(64347, 2), (64348, 2), (64349, 2)])

/-- Fully split scalar CSR row 144366, above 808417. -/
theorem row_144366 : ordinaryPi (FullData.A.row (144366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 808417) := ⟨Elkies28.K28Z016.datum938.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144366 : Fin 149155) 808417
    Elkies28.K28Z016.datum938.translatedRoot Elkies28.K28Z016.datum939.translatedRoot Elkies28.K28Z016.datum940.translatedRoot
    Elkies28.K28Z016.datum938.exponent Elkies28.K28Z016.datum939.exponent Elkies28.K28Z016.datum940.exponent
    Elkies28.K28Z016.datum938.root Elkies28.K28Z016.datum939.root Elkies28.K28Z016.datum940.root
    64355 64356 64357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum938 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum938 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum938 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum939 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum939 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum939 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum940 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum940 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum940 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144366) =
      [(64355, 2), (64356, 2), (64357, 2)])

/-- Fully split scalar CSR row 144367, above 808439. -/
theorem row_144367 : ordinaryPi (FullData.A.row (144367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 808439) := ⟨Elkies28.K28Z016.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144367 : Fin 149155) 808439
    Elkies28.K28Z016.datum941.translatedRoot Elkies28.K28Z016.datum942.translatedRoot Elkies28.K28Z016.datum943.translatedRoot
    Elkies28.K28Z016.datum941.exponent Elkies28.K28Z016.datum942.exponent Elkies28.K28Z016.datum943.exponent
    Elkies28.K28Z016.datum941.root Elkies28.K28Z016.datum942.root Elkies28.K28Z016.datum943.root
    64358 64359 64360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum941 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum941 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum941 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum942 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum942 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum942 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum943 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum943 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum943 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144367) =
      [(64358, 2), (64359, 2), (64360, 2)])

/-- Fully split scalar CSR row 144368, above 808589. -/
theorem row_144368 : ordinaryPi (FullData.A.row (144368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 808589) := ⟨Elkies28.K28Z016.datum947.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144368 : Fin 149155) 808589
    Elkies28.K28Z016.datum947.translatedRoot Elkies28.K28Z016.datum948.translatedRoot Elkies28.K28Z016.datum949.translatedRoot
    Elkies28.K28Z016.datum947.exponent Elkies28.K28Z016.datum948.exponent Elkies28.K28Z016.datum949.exponent
    Elkies28.K28Z016.datum947.root Elkies28.K28Z016.datum948.root Elkies28.K28Z016.datum949.root
    64364 64365 64366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum947 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum947 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum947 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum948 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum948 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum948 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum949 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum949 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum949 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144368) =
      [(64364, 2), (64365, 2), (64366, 2)])

/-- Fully split scalar CSR row 144369, above 808733. -/
theorem row_144369 : ordinaryPi (FullData.A.row (144369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 808733) := ⟨Elkies28.K28Z016.datum957.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144369 : Fin 149155) 808733
    Elkies28.K28Z016.datum957.translatedRoot Elkies28.K28Z016.datum958.translatedRoot Elkies28.K28Z016.datum959.translatedRoot
    Elkies28.K28Z016.datum957.exponent Elkies28.K28Z016.datum958.exponent Elkies28.K28Z016.datum959.exponent
    Elkies28.K28Z016.datum957.root Elkies28.K28Z016.datum958.root Elkies28.K28Z016.datum959.root
    64374 64375 64376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum957 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum957 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum957 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum958 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum958 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum958 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum959 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum959 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum959 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144369) =
      [(64374, 2), (64375, 2), (64376, 2)])

/-- Fully split scalar CSR row 144370, above 808777. -/
theorem row_144370 : ordinaryPi (FullData.A.row (144370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 808777) := ⟨Elkies28.K28Z016.datum964.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144370 : Fin 149155) 808777
    Elkies28.K28Z016.datum964.translatedRoot Elkies28.K28Z016.datum965.translatedRoot Elkies28.K28Z016.datum966.translatedRoot
    Elkies28.K28Z016.datum964.exponent Elkies28.K28Z016.datum965.exponent Elkies28.K28Z016.datum966.exponent
    Elkies28.K28Z016.datum964.root Elkies28.K28Z016.datum965.root Elkies28.K28Z016.datum966.root
    64381 64382 64383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum964 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum964 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum964 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum965 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum965 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum965 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum966 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum966 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum966 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144370) =
      [(64381, 2), (64382, 2), (64383, 2)])

/-- Fully split scalar CSR row 144371, above 808793. -/
theorem row_144371 : ordinaryPi (FullData.A.row (144371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 808793) := ⟨Elkies28.K28Z016.datum968.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144371 : Fin 149155) 808793
    Elkies28.K28Z016.datum968.translatedRoot Elkies28.K28Z016.datum969.translatedRoot Elkies28.K28Z016.datum970.translatedRoot
    Elkies28.K28Z016.datum968.exponent Elkies28.K28Z016.datum969.exponent Elkies28.K28Z016.datum970.exponent
    Elkies28.K28Z016.datum968.root Elkies28.K28Z016.datum969.root Elkies28.K28Z016.datum970.root
    64385 64386 64387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum968 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum968 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum968 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum969 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum969 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum969 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum970 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum970 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum970 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144371) =
      [(64385, 2), (64386, 2), (64387, 2)])

/-- Fully split scalar CSR row 144372, above 808837. -/
theorem row_144372 : ordinaryPi (FullData.A.row (144372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 808837) := ⟨Elkies28.K28Z016.datum971.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144372 : Fin 149155) 808837
    Elkies28.K28Z016.datum971.translatedRoot Elkies28.K28Z016.datum972.translatedRoot Elkies28.K28Z016.datum973.translatedRoot
    Elkies28.K28Z016.datum971.exponent Elkies28.K28Z016.datum972.exponent Elkies28.K28Z016.datum973.exponent
    Elkies28.K28Z016.datum971.root Elkies28.K28Z016.datum972.root Elkies28.K28Z016.datum973.root
    64388 64389 64390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum971 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum971 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum971 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum972 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum972 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum972 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum973 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum973 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum973 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144372) =
      [(64388, 2), (64389, 2), (64390, 2)])

/-- Fully split scalar CSR row 144373, above 809201. -/
theorem row_144373 : ordinaryPi (FullData.A.row (144373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 809201) := ⟨Elkies28.K28Z016.datum988.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144373 : Fin 149155) 809201
    Elkies28.K28Z016.datum988.translatedRoot Elkies28.K28Z016.datum989.translatedRoot Elkies28.K28Z016.datum990.translatedRoot
    Elkies28.K28Z016.datum988.exponent Elkies28.K28Z016.datum989.exponent Elkies28.K28Z016.datum990.exponent
    Elkies28.K28Z016.datum988.root Elkies28.K28Z016.datum989.root Elkies28.K28Z016.datum990.root
    64405 64406 64407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum988 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum988 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum988 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum989 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum989 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum989 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum990 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum990 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum990 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144373) =
      [(64405, 2), (64406, 2), (64407, 2)])

/-- Fully split scalar CSR row 144374, above 809261. -/
theorem row_144374 : ordinaryPi (FullData.A.row (144374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 809261) := ⟨Elkies28.K28Z016.datum991.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144374 : Fin 149155) 809261
    Elkies28.K28Z016.datum991.translatedRoot Elkies28.K28Z016.datum992.translatedRoot Elkies28.K28Z016.datum993.translatedRoot
    Elkies28.K28Z016.datum991.exponent Elkies28.K28Z016.datum992.exponent Elkies28.K28Z016.datum993.exponent
    Elkies28.K28Z016.datum991.root Elkies28.K28Z016.datum992.root Elkies28.K28Z016.datum993.root
    64408 64409 64410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum991 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum991 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum991 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum992 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum992 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum992 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum993 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum993 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum993 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144374) =
      [(64408, 2), (64409, 2), (64410, 2)])

/-- Fully split scalar CSR row 144375, above 809297. -/
theorem row_144375 : ordinaryPi (FullData.A.row (144375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 809297) := ⟨Elkies28.K28Z016.datum995.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144375 : Fin 149155) 809297
    Elkies28.K28Z016.datum995.translatedRoot Elkies28.K28Z016.datum996.translatedRoot Elkies28.K28Z016.datum997.translatedRoot
    Elkies28.K28Z016.datum995.exponent Elkies28.K28Z016.datum996.exponent Elkies28.K28Z016.datum997.exponent
    Elkies28.K28Z016.datum995.root Elkies28.K28Z016.datum996.root Elkies28.K28Z016.datum997.root
    64412 64413 64414
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum995 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum995 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum995 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum996 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum996 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum996 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum997 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum997 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum997 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64414, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144375) =
      [(64412, 2), (64413, 2), (64414, 2)])

/-- Fully split scalar CSR row 144376, above 809323. -/
theorem row_144376 : ordinaryPi (FullData.A.row (144376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 809323) := ⟨Elkies28.K28Z016.datum999.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144376 : Fin 149155) 809323
    Elkies28.K28Z016.datum999.translatedRoot Elkies28.K28Z017.datum000.translatedRoot Elkies28.K28Z017.datum001.translatedRoot
    Elkies28.K28Z016.datum999.exponent Elkies28.K28Z017.datum000.exponent Elkies28.K28Z017.datum001.exponent
    Elkies28.K28Z016.datum999.root Elkies28.K28Z017.datum000.root Elkies28.K28Z017.datum001.root
    64416 64417 64418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum999 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum999 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum999 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum000 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum000 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum000 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum001 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum001 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum001 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144376) =
      [(64416, 2), (64417, 2), (64418, 2)])

/-- Fully split scalar CSR row 144377, above 809407. -/
theorem row_144377 : ordinaryPi (FullData.A.row (144377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 809407) := ⟨Elkies28.K28Z017.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144377 : Fin 149155) 809407
    Elkies28.K28Z017.datum006.translatedRoot Elkies28.K28Z017.datum007.translatedRoot Elkies28.K28Z017.datum008.translatedRoot
    Elkies28.K28Z017.datum006.exponent Elkies28.K28Z017.datum007.exponent Elkies28.K28Z017.datum008.exponent
    Elkies28.K28Z017.datum006.root Elkies28.K28Z017.datum007.root Elkies28.K28Z017.datum008.root
    64423 64424 64425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum006 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum006 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum006 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum007 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum007 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum007 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum008 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum008 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum008 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144377) =
      [(64423, 2), (64424, 2), (64425, 2)])

/-- Fully split scalar CSR row 144378, above 809527. -/
theorem row_144378 : ordinaryPi (FullData.A.row (144378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 809527) := ⟨Elkies28.K28Z017.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144378 : Fin 149155) 809527
    Elkies28.K28Z017.datum011.translatedRoot Elkies28.K28Z017.datum012.translatedRoot Elkies28.K28Z017.datum013.translatedRoot
    Elkies28.K28Z017.datum011.exponent Elkies28.K28Z017.datum012.exponent Elkies28.K28Z017.datum013.exponent
    Elkies28.K28Z017.datum011.root Elkies28.K28Z017.datum012.root Elkies28.K28Z017.datum013.root
    64428 64429 64430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum011 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum011 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum011 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum012 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum012 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum012 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum013 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum013 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum013 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144378) =
      [(64428, 2), (64429, 2), (64430, 2)])

/-- Fully split scalar CSR row 144379, above 809741. -/
theorem row_144379 : ordinaryPi (FullData.A.row (144379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 809741) := ⟨Elkies28.K28Z017.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144379 : Fin 149155) 809741
    Elkies28.K28Z017.datum021.translatedRoot Elkies28.K28Z017.datum022.translatedRoot Elkies28.K28Z017.datum023.translatedRoot
    Elkies28.K28Z017.datum021.exponent Elkies28.K28Z017.datum022.exponent Elkies28.K28Z017.datum023.exponent
    Elkies28.K28Z017.datum021.root Elkies28.K28Z017.datum022.root Elkies28.K28Z017.datum023.root
    64438 64439 64440
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum021 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum021 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum021 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum022 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum022 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum022 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum023 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum023 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum023 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64440, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144379) =
      [(64438, 2), (64439, 2), (64440, 2)])

/-- Fully split scalar CSR row 144380, above 809843. -/
theorem row_144380 : ordinaryPi (FullData.A.row (144380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 809843) := ⟨Elkies28.K28Z017.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144380 : Fin 149155) 809843
    Elkies28.K28Z017.datum029.translatedRoot Elkies28.K28Z017.datum030.translatedRoot Elkies28.K28Z017.datum031.translatedRoot
    Elkies28.K28Z017.datum029.exponent Elkies28.K28Z017.datum030.exponent Elkies28.K28Z017.datum031.exponent
    Elkies28.K28Z017.datum029.root Elkies28.K28Z017.datum030.root Elkies28.K28Z017.datum031.root
    64446 64447 64448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum029 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum029 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum029 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum030 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum030 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum030 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum031 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum031 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum031 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144380) =
      [(64446, 2), (64447, 2), (64448, 2)])

/-- Fully split scalar CSR row 144381, above 809903. -/
theorem row_144381 : ordinaryPi (FullData.A.row (144381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 809903) := ⟨Elkies28.K28Z017.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144381 : Fin 149155) 809903
    Elkies28.K28Z017.datum033.translatedRoot Elkies28.K28Z017.datum034.translatedRoot Elkies28.K28Z017.datum035.translatedRoot
    Elkies28.K28Z017.datum033.exponent Elkies28.K28Z017.datum034.exponent Elkies28.K28Z017.datum035.exponent
    Elkies28.K28Z017.datum033.root Elkies28.K28Z017.datum034.root Elkies28.K28Z017.datum035.root
    64450 64451 64452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum033 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum033 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum033 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum034 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum034 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum034 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum035 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum035 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum035 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144381) =
      [(64450, 2), (64451, 2), (64452, 2)])

/-- Fully split scalar CSR row 144382, above 809917. -/
theorem row_144382 : ordinaryPi (FullData.A.row (144382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 809917) := ⟨Elkies28.K28Z017.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144382 : Fin 149155) 809917
    Elkies28.K28Z017.datum037.translatedRoot Elkies28.K28Z017.datum038.translatedRoot Elkies28.K28Z017.datum039.translatedRoot
    Elkies28.K28Z017.datum037.exponent Elkies28.K28Z017.datum038.exponent Elkies28.K28Z017.datum039.exponent
    Elkies28.K28Z017.datum037.root Elkies28.K28Z017.datum038.root Elkies28.K28Z017.datum039.root
    64454 64455 64456
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum037 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum037 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum037 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum038 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum038 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum038 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum039 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum039 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum039 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64456, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144382) =
      [(64454, 2), (64455, 2), (64456, 2)])

/-- Fully split scalar CSR row 144383, above 809993. -/
theorem row_144383 : ordinaryPi (FullData.A.row (144383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 809993) := ⟨Elkies28.K28Z017.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144383 : Fin 149155) 809993
    Elkies28.K28Z017.datum042.translatedRoot Elkies28.K28Z017.datum043.translatedRoot Elkies28.K28Z017.datum044.translatedRoot
    Elkies28.K28Z017.datum042.exponent Elkies28.K28Z017.datum043.exponent Elkies28.K28Z017.datum044.exponent
    Elkies28.K28Z017.datum042.root Elkies28.K28Z017.datum043.root Elkies28.K28Z017.datum044.root
    64459 64460 64461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum042 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum042 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum042 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum043 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum043 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum043 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum044 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum044 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum044 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144383) =
      [(64459, 2), (64460, 2), (64461, 2)])

/-- Fully split scalar CSR row 144384, above 810059. -/
theorem row_144384 : ordinaryPi (FullData.A.row (144384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810059) := ⟨Elkies28.K28Z017.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144384 : Fin 149155) 810059
    Elkies28.K28Z017.datum048.translatedRoot Elkies28.K28Z017.datum049.translatedRoot Elkies28.K28Z017.datum050.translatedRoot
    Elkies28.K28Z017.datum048.exponent Elkies28.K28Z017.datum049.exponent Elkies28.K28Z017.datum050.exponent
    Elkies28.K28Z017.datum048.root Elkies28.K28Z017.datum049.root Elkies28.K28Z017.datum050.root
    64465 64466 64467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum048 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum048 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum048 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum049 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum049 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum049 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum050 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum050 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum050 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144384) =
      [(64465, 2), (64466, 2), (64467, 2)])

/-- Fully split scalar CSR row 144385, above 810071. -/
theorem row_144385 : ordinaryPi (FullData.A.row (144385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810071) := ⟨Elkies28.K28Z017.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144385 : Fin 149155) 810071
    Elkies28.K28Z017.datum051.translatedRoot Elkies28.K28Z017.datum052.translatedRoot Elkies28.K28Z017.datum053.translatedRoot
    Elkies28.K28Z017.datum051.exponent Elkies28.K28Z017.datum052.exponent Elkies28.K28Z017.datum053.exponent
    Elkies28.K28Z017.datum051.root Elkies28.K28Z017.datum052.root Elkies28.K28Z017.datum053.root
    64468 64469 64470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum051 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum051 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum051 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum052 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum052 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum052 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum053 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum053 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum053 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144385) =
      [(64468, 2), (64469, 2), (64470, 2)])

/-- Fully split scalar CSR row 144386, above 810209. -/
theorem row_144386 : ordinaryPi (FullData.A.row (144386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810209) := ⟨Elkies28.K28Z017.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144386 : Fin 149155) 810209
    Elkies28.K28Z017.datum059.translatedRoot Elkies28.K28Z017.datum060.translatedRoot Elkies28.K28Z017.datum061.translatedRoot
    Elkies28.K28Z017.datum059.exponent Elkies28.K28Z017.datum060.exponent Elkies28.K28Z017.datum061.exponent
    Elkies28.K28Z017.datum059.root Elkies28.K28Z017.datum060.root Elkies28.K28Z017.datum061.root
    64476 64477 64478
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum059 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum059 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum059 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum060 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum060 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum060 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum061 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum061 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum061 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64478, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144386) =
      [(64476, 2), (64477, 2), (64478, 2)])

/-- Fully split scalar CSR row 144387, above 810253. -/
theorem row_144387 : ordinaryPi (FullData.A.row (144387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810253) := ⟨Elkies28.K28Z017.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144387 : Fin 149155) 810253
    Elkies28.K28Z017.datum063.translatedRoot Elkies28.K28Z017.datum064.translatedRoot Elkies28.K28Z017.datum065.translatedRoot
    Elkies28.K28Z017.datum063.exponent Elkies28.K28Z017.datum064.exponent Elkies28.K28Z017.datum065.exponent
    Elkies28.K28Z017.datum063.root Elkies28.K28Z017.datum064.root Elkies28.K28Z017.datum065.root
    64480 64481 64482
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum063 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum063 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum063 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum064 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum064 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum064 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum065 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum065 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum065 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64482, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144387) =
      [(64480, 2), (64481, 2), (64482, 2)])

/-- Fully split scalar CSR row 144388, above 810307. -/
theorem row_144388 : ordinaryPi (FullData.A.row (144388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810307) := ⟨Elkies28.K28Z017.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144388 : Fin 149155) 810307
    Elkies28.K28Z017.datum069.translatedRoot Elkies28.K28Z017.datum070.translatedRoot Elkies28.K28Z017.datum071.translatedRoot
    Elkies28.K28Z017.datum069.exponent Elkies28.K28Z017.datum070.exponent Elkies28.K28Z017.datum071.exponent
    Elkies28.K28Z017.datum069.root Elkies28.K28Z017.datum070.root Elkies28.K28Z017.datum071.root
    64486 64487 64488
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum069 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum069 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum069 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum070 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum070 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum070 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum071 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum071 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum071 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64488, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144388) =
      [(64486, 2), (64487, 2), (64488, 2)])

/-- Fully split scalar CSR row 144389, above 810427. -/
theorem row_144389 : ordinaryPi (FullData.A.row (144389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810427) := ⟨Elkies28.K28Z017.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144389 : Fin 149155) 810427
    Elkies28.K28Z017.datum078.translatedRoot Elkies28.K28Z017.datum079.translatedRoot Elkies28.K28Z017.datum080.translatedRoot
    Elkies28.K28Z017.datum078.exponent Elkies28.K28Z017.datum079.exponent Elkies28.K28Z017.datum080.exponent
    Elkies28.K28Z017.datum078.root Elkies28.K28Z017.datum079.root Elkies28.K28Z017.datum080.root
    64495 64496 64497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum078 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum078 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum078 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum079 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum079 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum079 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum080 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum080 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum080 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144389) =
      [(64495, 2), (64496, 2), (64497, 2)])

/-- Fully split scalar CSR row 144390, above 810437. -/
theorem row_144390 : ordinaryPi (FullData.A.row (144390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810437) := ⟨Elkies28.K28Z017.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144390 : Fin 149155) 810437
    Elkies28.K28Z017.datum081.translatedRoot Elkies28.K28Z017.datum082.translatedRoot Elkies28.K28Z017.datum083.translatedRoot
    Elkies28.K28Z017.datum081.exponent Elkies28.K28Z017.datum082.exponent Elkies28.K28Z017.datum083.exponent
    Elkies28.K28Z017.datum081.root Elkies28.K28Z017.datum082.root Elkies28.K28Z017.datum083.root
    64498 64499 64500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum081 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum081 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum081 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum082 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum082 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum082 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum083 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum083 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum083 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144390) =
      [(64498, 2), (64499, 2), (64500, 2)])

/-- Fully split scalar CSR row 144391, above 810443. -/
theorem row_144391 : ordinaryPi (FullData.A.row (144391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810443) := ⟨Elkies28.K28Z017.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144391 : Fin 149155) 810443
    Elkies28.K28Z017.datum084.translatedRoot Elkies28.K28Z017.datum085.translatedRoot Elkies28.K28Z017.datum086.translatedRoot
    Elkies28.K28Z017.datum084.exponent Elkies28.K28Z017.datum085.exponent Elkies28.K28Z017.datum086.exponent
    Elkies28.K28Z017.datum084.root Elkies28.K28Z017.datum085.root Elkies28.K28Z017.datum086.root
    64501 64502 64503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum084 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum084 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum084 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum085 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum085 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum085 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum086 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum086 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum086 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144391) =
      [(64501, 2), (64502, 2), (64503, 2)])

/-- Fully split scalar CSR row 144392, above 810533. -/
theorem row_144392 : ordinaryPi (FullData.A.row (144392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810533) := ⟨Elkies28.K28Z017.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144392 : Fin 149155) 810533
    Elkies28.K28Z017.datum092.translatedRoot Elkies28.K28Z017.datum093.translatedRoot Elkies28.K28Z017.datum094.translatedRoot
    Elkies28.K28Z017.datum092.exponent Elkies28.K28Z017.datum093.exponent Elkies28.K28Z017.datum094.exponent
    Elkies28.K28Z017.datum092.root Elkies28.K28Z017.datum093.root Elkies28.K28Z017.datum094.root
    64509 64510 64511
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum092 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum092 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum092 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum093 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum093 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum093 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum094 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum094 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum094 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64511, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144392) =
      [(64509, 2), (64510, 2), (64511, 2)])

/-- Fully split scalar CSR row 144393, above 810541. -/
theorem row_144393 : ordinaryPi (FullData.A.row (144393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810541) := ⟨Elkies28.K28Z017.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144393 : Fin 149155) 810541
    Elkies28.K28Z017.datum096.translatedRoot Elkies28.K28Z017.datum097.translatedRoot Elkies28.K28Z017.datum098.translatedRoot
    Elkies28.K28Z017.datum096.exponent Elkies28.K28Z017.datum097.exponent Elkies28.K28Z017.datum098.exponent
    Elkies28.K28Z017.datum096.root Elkies28.K28Z017.datum097.root Elkies28.K28Z017.datum098.root
    64513 64514 64515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum096 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum096 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum096 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum097 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum097 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum097 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum098 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum098 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum098 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144393) =
      [(64513, 2), (64514, 2), (64515, 2)])

/-- Fully split scalar CSR row 144394, above 810547. -/
theorem row_144394 : ordinaryPi (FullData.A.row (144394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810547) := ⟨Elkies28.K28Z017.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144394 : Fin 149155) 810547
    Elkies28.K28Z017.datum099.translatedRoot Elkies28.K28Z017.datum100.translatedRoot Elkies28.K28Z017.datum101.translatedRoot
    Elkies28.K28Z017.datum099.exponent Elkies28.K28Z017.datum100.exponent Elkies28.K28Z017.datum101.exponent
    Elkies28.K28Z017.datum099.root Elkies28.K28Z017.datum100.root Elkies28.K28Z017.datum101.root
    64516 64517 64518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum099 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum099 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum099 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum100 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum100 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum100 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum101 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum101 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum101 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144394) =
      [(64516, 2), (64517, 2), (64518, 2)])

/-- Fully split scalar CSR row 144395, above 810697. -/
theorem row_144395 : ordinaryPi (FullData.A.row (144395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810697) := ⟨Elkies28.K28Z017.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144395 : Fin 149155) 810697
    Elkies28.K28Z017.datum110.translatedRoot Elkies28.K28Z017.datum111.translatedRoot Elkies28.K28Z017.datum112.translatedRoot
    Elkies28.K28Z017.datum110.exponent Elkies28.K28Z017.datum111.exponent Elkies28.K28Z017.datum112.exponent
    Elkies28.K28Z017.datum110.root Elkies28.K28Z017.datum111.root Elkies28.K28Z017.datum112.root
    64527 64528 64529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum110 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum110 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum110 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum111 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum111 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum111 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum112 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum112 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum112 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144395) =
      [(64527, 2), (64528, 2), (64529, 2)])

/-- Fully split scalar CSR row 144396, above 810737. -/
theorem row_144396 : ordinaryPi (FullData.A.row (144396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810737) := ⟨Elkies28.K28Z017.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144396 : Fin 149155) 810737
    Elkies28.K28Z017.datum113.translatedRoot Elkies28.K28Z017.datum114.translatedRoot Elkies28.K28Z017.datum115.translatedRoot
    Elkies28.K28Z017.datum113.exponent Elkies28.K28Z017.datum114.exponent Elkies28.K28Z017.datum115.exponent
    Elkies28.K28Z017.datum113.root Elkies28.K28Z017.datum114.root Elkies28.K28Z017.datum115.root
    64530 64531 64532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum113 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum113 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum113 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum114 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum114 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum114 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum115 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum115 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum115 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144396) =
      [(64530, 2), (64531, 2), (64532, 2)])

/-- Fully split scalar CSR row 144397, above 810809. -/
theorem row_144397 : ordinaryPi (FullData.A.row (144397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810809) := ⟨Elkies28.K28Z017.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144397 : Fin 149155) 810809
    Elkies28.K28Z017.datum118.translatedRoot Elkies28.K28Z017.datum119.translatedRoot Elkies28.K28Z017.datum120.translatedRoot
    Elkies28.K28Z017.datum118.exponent Elkies28.K28Z017.datum119.exponent Elkies28.K28Z017.datum120.exponent
    Elkies28.K28Z017.datum118.root Elkies28.K28Z017.datum119.root Elkies28.K28Z017.datum120.root
    64535 64536 64537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum118 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum118 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum118 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum119 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum119 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum119 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum120 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum120 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum120 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144397) =
      [(64535, 2), (64536, 2), (64537, 2)])

/-- Fully split scalar CSR row 144398, above 810871. -/
theorem row_144398 : ordinaryPi (FullData.A.row (144398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810871) := ⟨Elkies28.K28Z017.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144398 : Fin 149155) 810871
    Elkies28.K28Z017.datum122.translatedRoot Elkies28.K28Z017.datum123.translatedRoot Elkies28.K28Z017.datum124.translatedRoot
    Elkies28.K28Z017.datum122.exponent Elkies28.K28Z017.datum123.exponent Elkies28.K28Z017.datum124.exponent
    Elkies28.K28Z017.datum122.root Elkies28.K28Z017.datum123.root Elkies28.K28Z017.datum124.root
    64539 64540 64541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum122 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum122 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum122 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum123 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum123 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum123 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum124 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum124 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum124 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144398) =
      [(64539, 2), (64540, 2), (64541, 2)])

/-- Fully split scalar CSR row 144399, above 810907. -/
theorem row_144399 : ordinaryPi (FullData.A.row (144399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810907) := ⟨Elkies28.K28Z017.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144399 : Fin 149155) 810907
    Elkies28.K28Z017.datum126.translatedRoot Elkies28.K28Z017.datum127.translatedRoot Elkies28.K28Z017.datum128.translatedRoot
    Elkies28.K28Z017.datum126.exponent Elkies28.K28Z017.datum127.exponent Elkies28.K28Z017.datum128.exponent
    Elkies28.K28Z017.datum126.root Elkies28.K28Z017.datum127.root Elkies28.K28Z017.datum128.root
    64543 64544 64545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum126 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum126 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum126 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum127 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum127 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum127 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum128 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum128 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum128 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144399) =
      [(64543, 2), (64544, 2), (64545, 2)])

/-- Fully split scalar CSR row 144400, above 810941. -/
theorem row_144400 : ordinaryPi (FullData.A.row (144400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 810941) := ⟨Elkies28.K28Z017.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144400 : Fin 149155) 810941
    Elkies28.K28Z017.datum129.translatedRoot Elkies28.K28Z017.datum130.translatedRoot Elkies28.K28Z017.datum131.translatedRoot
    Elkies28.K28Z017.datum129.exponent Elkies28.K28Z017.datum130.exponent Elkies28.K28Z017.datum131.exponent
    Elkies28.K28Z017.datum129.root Elkies28.K28Z017.datum130.root Elkies28.K28Z017.datum131.root
    64546 64547 64548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum129 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum129 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum129 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum130 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum130 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum130 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum131 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum131 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum131 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144400) =
      [(64546, 2), (64547, 2), (64548, 2)])

/-- Fully split scalar CSR row 144401, above 811081. -/
theorem row_144401 : ordinaryPi (FullData.A.row (144401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 811081) := ⟨Elkies28.K28Z017.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144401 : Fin 149155) 811081
    Elkies28.K28Z017.datum138.translatedRoot Elkies28.K28Z017.datum139.translatedRoot Elkies28.K28Z017.datum140.translatedRoot
    Elkies28.K28Z017.datum138.exponent Elkies28.K28Z017.datum139.exponent Elkies28.K28Z017.datum140.exponent
    Elkies28.K28Z017.datum138.root Elkies28.K28Z017.datum139.root Elkies28.K28Z017.datum140.root
    64555 64556 64557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum138 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum138 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum138 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum139 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum139 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum139 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum140 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum140 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum140 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144401) =
      [(64555, 2), (64556, 2), (64557, 2)])

/-- Fully split scalar CSR row 144402, above 811163. -/
theorem row_144402 : ordinaryPi (FullData.A.row (144402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 811163) := ⟨Elkies28.K28Z017.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144402 : Fin 149155) 811163
    Elkies28.K28Z017.datum145.translatedRoot Elkies28.K28Z017.datum146.translatedRoot Elkies28.K28Z017.datum147.translatedRoot
    Elkies28.K28Z017.datum145.exponent Elkies28.K28Z017.datum146.exponent Elkies28.K28Z017.datum147.exponent
    Elkies28.K28Z017.datum145.root Elkies28.K28Z017.datum146.root Elkies28.K28Z017.datum147.root
    64562 64563 64564
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum145 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum145 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum145 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum146 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum146 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum146 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum147 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum147 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum147 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64564, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144402) =
      [(64562, 2), (64563, 2), (64564, 2)])

/-- Fully split scalar CSR row 144403, above 811493. -/
theorem row_144403 : ordinaryPi (FullData.A.row (144403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 811493) := ⟨Elkies28.K28Z017.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144403 : Fin 149155) 811493
    Elkies28.K28Z017.datum162.translatedRoot Elkies28.K28Z017.datum163.translatedRoot Elkies28.K28Z017.datum164.translatedRoot
    Elkies28.K28Z017.datum162.exponent Elkies28.K28Z017.datum163.exponent Elkies28.K28Z017.datum164.exponent
    Elkies28.K28Z017.datum162.root Elkies28.K28Z017.datum163.root Elkies28.K28Z017.datum164.root
    64579 64580 64581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum162 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum162 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum162 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum163 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum163 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum163 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum164 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum164 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum164 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144403) =
      [(64579, 2), (64580, 2), (64581, 2)])

/-- Fully split scalar CSR row 144404, above 811553. -/
theorem row_144404 : ordinaryPi (FullData.A.row (144404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 811553) := ⟨Elkies28.K28Z017.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144404 : Fin 149155) 811553
    Elkies28.K28Z017.datum167.translatedRoot Elkies28.K28Z017.datum168.translatedRoot Elkies28.K28Z017.datum169.translatedRoot
    Elkies28.K28Z017.datum167.exponent Elkies28.K28Z017.datum168.exponent Elkies28.K28Z017.datum169.exponent
    Elkies28.K28Z017.datum167.root Elkies28.K28Z017.datum168.root Elkies28.K28Z017.datum169.root
    64584 64585 64586
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum167 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum167 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum167 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum168 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum168 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum168 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum169 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum169 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum169 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64586, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144404) =
      [(64584, 2), (64585, 2), (64586, 2)])

/-- Fully split scalar CSR row 144405, above 811703. -/
theorem row_144405 : ordinaryPi (FullData.A.row (144405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 811703) := ⟨Elkies28.K28Z017.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144405 : Fin 149155) 811703
    Elkies28.K28Z017.datum176.translatedRoot Elkies28.K28Z017.datum177.translatedRoot Elkies28.K28Z017.datum178.translatedRoot
    Elkies28.K28Z017.datum176.exponent Elkies28.K28Z017.datum177.exponent Elkies28.K28Z017.datum178.exponent
    Elkies28.K28Z017.datum176.root Elkies28.K28Z017.datum177.root Elkies28.K28Z017.datum178.root
    64593 64594 64595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum176 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum176 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum176 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum177 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum177 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum177 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum178 ∈ Elkies28.K28C322.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum178 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum178 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144405) =
      [(64593, 2), (64594, 2), (64595, 2)])

/-- Fully split scalar CSR row 144406, above 811861. -/
theorem row_144406 : ordinaryPi (FullData.A.row (144406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 811861) := ⟨Elkies28.K28Z017.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144406 : Fin 149155) 811861
    Elkies28.K28Z017.datum184.translatedRoot Elkies28.K28Z017.datum185.translatedRoot Elkies28.K28Z017.datum186.translatedRoot
    Elkies28.K28Z017.datum184.exponent Elkies28.K28Z017.datum185.exponent Elkies28.K28Z017.datum186.exponent
    Elkies28.K28Z017.datum184.root Elkies28.K28Z017.datum185.root Elkies28.K28Z017.datum186.root
    64601 64602 64603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum184 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum184 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum184 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum185 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum185 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum185 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum186 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum186 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum186 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144406) =
      [(64601, 2), (64602, 2), (64603, 2)])

/-- Fully split scalar CSR row 144407, above 811957. -/
theorem row_144407 : ordinaryPi (FullData.A.row (144407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 811957) := ⟨Elkies28.K28Z017.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144407 : Fin 149155) 811957
    Elkies28.K28Z017.datum188.translatedRoot Elkies28.K28Z017.datum189.translatedRoot Elkies28.K28Z017.datum190.translatedRoot
    Elkies28.K28Z017.datum188.exponent Elkies28.K28Z017.datum189.exponent Elkies28.K28Z017.datum190.exponent
    Elkies28.K28Z017.datum188.root Elkies28.K28Z017.datum189.root Elkies28.K28Z017.datum190.root
    64605 64606 64607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum188 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum188 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum188 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum189 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum189 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum189 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum190 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum190 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum190 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144407) =
      [(64605, 2), (64606, 2), (64607, 2)])

/-- Fully split scalar CSR row 144408, above 811981. -/
theorem row_144408 : ordinaryPi (FullData.A.row (144408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 811981) := ⟨Elkies28.K28Z017.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144408 : Fin 149155) 811981
    Elkies28.K28Z017.datum192.translatedRoot Elkies28.K28Z017.datum193.translatedRoot Elkies28.K28Z017.datum194.translatedRoot
    Elkies28.K28Z017.datum192.exponent Elkies28.K28Z017.datum193.exponent Elkies28.K28Z017.datum194.exponent
    Elkies28.K28Z017.datum192.root Elkies28.K28Z017.datum193.root Elkies28.K28Z017.datum194.root
    64609 64610 64611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum192 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum192 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum192 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum193 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum193 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum193 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum194 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum194 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum194 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144408) =
      [(64609, 2), (64610, 2), (64611, 2)])

/-- Fully split scalar CSR row 144409, above 812051. -/
theorem row_144409 : ordinaryPi (FullData.A.row (144409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 812051) := ⟨Elkies28.K28Z017.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144409 : Fin 149155) 812051
    Elkies28.K28Z017.datum198.translatedRoot Elkies28.K28Z017.datum199.translatedRoot Elkies28.K28Z017.datum200.translatedRoot
    Elkies28.K28Z017.datum198.exponent Elkies28.K28Z017.datum199.exponent Elkies28.K28Z017.datum200.exponent
    Elkies28.K28Z017.datum198.root Elkies28.K28Z017.datum199.root Elkies28.K28Z017.datum200.root
    64615 64616 64617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum198 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum198 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum198 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum199 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum199 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum199 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum200 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum200 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum200 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144409) =
      [(64615, 2), (64616, 2), (64617, 2)])

/-- Fully split scalar CSR row 144410, above 812309. -/
theorem row_144410 : ordinaryPi (FullData.A.row (144410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 812309) := ⟨Elkies28.K28Z017.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144410 : Fin 149155) 812309
    Elkies28.K28Z017.datum213.translatedRoot Elkies28.K28Z017.datum214.translatedRoot Elkies28.K28Z017.datum215.translatedRoot
    Elkies28.K28Z017.datum213.exponent Elkies28.K28Z017.datum214.exponent Elkies28.K28Z017.datum215.exponent
    Elkies28.K28Z017.datum213.root Elkies28.K28Z017.datum214.root Elkies28.K28Z017.datum215.root
    64630 64631 64632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum213 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum213 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum213 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum214 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum214 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum214 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum215 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum215 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum215 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144410) =
      [(64630, 2), (64631, 2), (64632, 2)])

/-- Fully split scalar CSR row 144411, above 812353. -/
theorem row_144411 : ordinaryPi (FullData.A.row (144411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 812353) := ⟨Elkies28.K28Z017.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144411 : Fin 149155) 812353
    Elkies28.K28Z017.datum218.translatedRoot Elkies28.K28Z017.datum219.translatedRoot Elkies28.K28Z017.datum220.translatedRoot
    Elkies28.K28Z017.datum218.exponent Elkies28.K28Z017.datum219.exponent Elkies28.K28Z017.datum220.exponent
    Elkies28.K28Z017.datum218.root Elkies28.K28Z017.datum219.root Elkies28.K28Z017.datum220.root
    64635 64636 64637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum218 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum218 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum218 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum219 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum219 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum219 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum220 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum220 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum220 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144411) =
      [(64635, 2), (64636, 2), (64637, 2)])

/-- Fully split scalar CSR row 144412, above 812387. -/
theorem row_144412 : ordinaryPi (FullData.A.row (144412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 812387) := ⟨Elkies28.K28Z017.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144412 : Fin 149155) 812387
    Elkies28.K28Z017.datum223.translatedRoot Elkies28.K28Z017.datum224.translatedRoot Elkies28.K28Z017.datum225.translatedRoot
    Elkies28.K28Z017.datum223.exponent Elkies28.K28Z017.datum224.exponent Elkies28.K28Z017.datum225.exponent
    Elkies28.K28Z017.datum223.root Elkies28.K28Z017.datum224.root Elkies28.K28Z017.datum225.root
    64640 64641 64642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum223 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum223 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum223 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum224 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum224 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum224 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum225 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum225 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum225 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144412) =
      [(64640, 2), (64641, 2), (64642, 2)])

/-- Fully split scalar CSR row 144413, above 812501. -/
theorem row_144413 : ordinaryPi (FullData.A.row (144413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 812501) := ⟨Elkies28.K28Z017.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144413 : Fin 149155) 812501
    Elkies28.K28Z017.datum230.translatedRoot Elkies28.K28Z017.datum231.translatedRoot Elkies28.K28Z017.datum232.translatedRoot
    Elkies28.K28Z017.datum230.exponent Elkies28.K28Z017.datum231.exponent Elkies28.K28Z017.datum232.exponent
    Elkies28.K28Z017.datum230.root Elkies28.K28Z017.datum231.root Elkies28.K28Z017.datum232.root
    64647 64648 64649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum230 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum230 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum230 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum231 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum231 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum231 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum232 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum232 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum232 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144413) =
      [(64647, 2), (64648, 2), (64649, 2)])

/-- Fully split scalar CSR row 144414, above 812633. -/
theorem row_144414 : ordinaryPi (FullData.A.row (144414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 812633) := ⟨Elkies28.K28Z017.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144414 : Fin 149155) 812633
    Elkies28.K28Z017.datum236.translatedRoot Elkies28.K28Z017.datum237.translatedRoot Elkies28.K28Z017.datum238.translatedRoot
    Elkies28.K28Z017.datum236.exponent Elkies28.K28Z017.datum237.exponent Elkies28.K28Z017.datum238.exponent
    Elkies28.K28Z017.datum236.root Elkies28.K28Z017.datum237.root Elkies28.K28Z017.datum238.root
    64653 64654 64655
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum236 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum236 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum236 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum237 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum237 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum237 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum238 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum238 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum238 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64655, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144414) =
      [(64653, 2), (64654, 2), (64655, 2)])

/-- Fully split scalar CSR row 144415, above 812711. -/
theorem row_144415 : ordinaryPi (FullData.A.row (144415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 812711) := ⟨Elkies28.K28Z017.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144415 : Fin 149155) 812711
    Elkies28.K28Z017.datum244.translatedRoot Elkies28.K28Z017.datum245.translatedRoot Elkies28.K28Z017.datum246.translatedRoot
    Elkies28.K28Z017.datum244.exponent Elkies28.K28Z017.datum245.exponent Elkies28.K28Z017.datum246.exponent
    Elkies28.K28Z017.datum244.root Elkies28.K28Z017.datum245.root Elkies28.K28Z017.datum246.root
    64661 64662 64663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum244 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum244 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum244 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum245 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum245 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum245 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum246 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum246 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum246 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144415) =
      [(64661, 2), (64662, 2), (64663, 2)])

/-- Fully split scalar CSR row 144416, above 812807. -/
theorem row_144416 : ordinaryPi (FullData.A.row (144416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 812807) := ⟨Elkies28.K28Z017.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144416 : Fin 149155) 812807
    Elkies28.K28Z017.datum250.translatedRoot Elkies28.K28Z017.datum251.translatedRoot Elkies28.K28Z017.datum252.translatedRoot
    Elkies28.K28Z017.datum250.exponent Elkies28.K28Z017.datum251.exponent Elkies28.K28Z017.datum252.exponent
    Elkies28.K28Z017.datum250.root Elkies28.K28Z017.datum251.root Elkies28.K28Z017.datum252.root
    64667 64668 64669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum250 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum250 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum250 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum251 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum251 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum251 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum252 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum252 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum252 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144416) =
      [(64667, 2), (64668, 2), (64669, 2)])

/-- Fully split scalar CSR row 144417, above 812921. -/
theorem row_144417 : ordinaryPi (FullData.A.row (144417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 812921) := ⟨Elkies28.K28Z017.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144417 : Fin 149155) 812921
    Elkies28.K28Z017.datum254.translatedRoot Elkies28.K28Z017.datum255.translatedRoot Elkies28.K28Z017.datum256.translatedRoot
    Elkies28.K28Z017.datum254.exponent Elkies28.K28Z017.datum255.exponent Elkies28.K28Z017.datum256.exponent
    Elkies28.K28Z017.datum254.root Elkies28.K28Z017.datum255.root Elkies28.K28Z017.datum256.root
    64671 64672 64673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum254 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum254 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum254 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum255 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum255 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum255 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum256 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum256 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum256 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144417) =
      [(64671, 2), (64672, 2), (64673, 2)])

/-- Fully split scalar CSR row 144418, above 813091. -/
theorem row_144418 : ordinaryPi (FullData.A.row (144418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 813091) := ⟨Elkies28.K28Z017.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144418 : Fin 149155) 813091
    Elkies28.K28Z017.datum264.translatedRoot Elkies28.K28Z017.datum265.translatedRoot Elkies28.K28Z017.datum266.translatedRoot
    Elkies28.K28Z017.datum264.exponent Elkies28.K28Z017.datum265.exponent Elkies28.K28Z017.datum266.exponent
    Elkies28.K28Z017.datum264.root Elkies28.K28Z017.datum265.root Elkies28.K28Z017.datum266.root
    64681 64682 64683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum264 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum264 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum264 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum265 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum265 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum265 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum266 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum266 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum266 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144418) =
      [(64681, 2), (64682, 2), (64683, 2)])

/-- Fully split scalar CSR row 144419, above 813287. -/
theorem row_144419 : ordinaryPi (FullData.A.row (144419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 813287) := ⟨Elkies28.K28Z017.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144419 : Fin 149155) 813287
    Elkies28.K28Z017.datum278.translatedRoot Elkies28.K28Z017.datum279.translatedRoot Elkies28.K28Z017.datum280.translatedRoot
    Elkies28.K28Z017.datum278.exponent Elkies28.K28Z017.datum279.exponent Elkies28.K28Z017.datum280.exponent
    Elkies28.K28Z017.datum278.root Elkies28.K28Z017.datum279.root Elkies28.K28Z017.datum280.root
    64695 64696 64697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum278 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum278 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum278 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum279 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum279 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum279 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum280 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum280 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum280 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144419) =
      [(64695, 2), (64696, 2), (64697, 2)])

/-- Fully split scalar CSR row 144420, above 813401. -/
theorem row_144420 : ordinaryPi (FullData.A.row (144420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 813401) := ⟨Elkies28.K28Z017.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144420 : Fin 149155) 813401
    Elkies28.K28Z017.datum283.translatedRoot Elkies28.K28Z017.datum284.translatedRoot Elkies28.K28Z017.datum285.translatedRoot
    Elkies28.K28Z017.datum283.exponent Elkies28.K28Z017.datum284.exponent Elkies28.K28Z017.datum285.exponent
    Elkies28.K28Z017.datum283.root Elkies28.K28Z017.datum284.root Elkies28.K28Z017.datum285.root
    64700 64701 64702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum283 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum283 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum283 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum284 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum284 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum284 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum285 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum285 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum285 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144420) =
      [(64700, 2), (64701, 2), (64702, 2)])

/-- Fully split scalar CSR row 144421, above 813541. -/
theorem row_144421 : ordinaryPi (FullData.A.row (144421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 813541) := ⟨Elkies28.K28Z017.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144421 : Fin 149155) 813541
    Elkies28.K28Z017.datum290.translatedRoot Elkies28.K28Z017.datum291.translatedRoot Elkies28.K28Z017.datum292.translatedRoot
    Elkies28.K28Z017.datum290.exponent Elkies28.K28Z017.datum291.exponent Elkies28.K28Z017.datum292.exponent
    Elkies28.K28Z017.datum290.root Elkies28.K28Z017.datum291.root Elkies28.K28Z017.datum292.root
    64707 64708 64709
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum290 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum290 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum290 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum291 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum291 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum291 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum292 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum292 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum292 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64709, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144421) =
      [(64707, 2), (64708, 2), (64709, 2)])

/-- Fully split scalar CSR row 144422, above 813721. -/
theorem row_144422 : ordinaryPi (FullData.A.row (144422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 813721) := ⟨Elkies28.K28Z017.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144422 : Fin 149155) 813721
    Elkies28.K28Z017.datum300.translatedRoot Elkies28.K28Z017.datum301.translatedRoot Elkies28.K28Z017.datum302.translatedRoot
    Elkies28.K28Z017.datum300.exponent Elkies28.K28Z017.datum301.exponent Elkies28.K28Z017.datum302.exponent
    Elkies28.K28Z017.datum300.root Elkies28.K28Z017.datum301.root Elkies28.K28Z017.datum302.root
    64717 64718 64719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum300 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum300 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum300 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum301 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum301 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum301 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum302 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum302 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum302 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144422) =
      [(64717, 2), (64718, 2), (64719, 2)])

/-- Fully split scalar CSR row 144423, above 813833. -/
theorem row_144423 : ordinaryPi (FullData.A.row (144423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 813833) := ⟨Elkies28.K28Z017.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144423 : Fin 149155) 813833
    Elkies28.K28Z017.datum307.translatedRoot Elkies28.K28Z017.datum308.translatedRoot Elkies28.K28Z017.datum309.translatedRoot
    Elkies28.K28Z017.datum307.exponent Elkies28.K28Z017.datum308.exponent Elkies28.K28Z017.datum309.exponent
    Elkies28.K28Z017.datum307.root Elkies28.K28Z017.datum308.root Elkies28.K28Z017.datum309.root
    64724 64725 64726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum307 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum307 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum307 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum308 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum308 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum308 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum309 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum309 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum309 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144423) =
      [(64724, 2), (64725, 2), (64726, 2)])

/-- Fully split scalar CSR row 144424, above 813847. -/
theorem row_144424 : ordinaryPi (FullData.A.row (144424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 813847) := ⟨Elkies28.K28Z017.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144424 : Fin 149155) 813847
    Elkies28.K28Z017.datum310.translatedRoot Elkies28.K28Z017.datum311.translatedRoot Elkies28.K28Z017.datum312.translatedRoot
    Elkies28.K28Z017.datum310.exponent Elkies28.K28Z017.datum311.exponent Elkies28.K28Z017.datum312.exponent
    Elkies28.K28Z017.datum310.root Elkies28.K28Z017.datum311.root Elkies28.K28Z017.datum312.root
    64727 64728 64729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum310 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum310 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum310 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum311 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum311 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum311 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum312 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum312 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum312 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144424) =
      [(64727, 2), (64728, 2), (64729, 2)])

/-- Fully split scalar CSR row 144425, above 813863. -/
theorem row_144425 : ordinaryPi (FullData.A.row (144425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 813863) := ⟨Elkies28.K28Z017.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144425 : Fin 149155) 813863
    Elkies28.K28Z017.datum313.translatedRoot Elkies28.K28Z017.datum314.translatedRoot Elkies28.K28Z017.datum315.translatedRoot
    Elkies28.K28Z017.datum313.exponent Elkies28.K28Z017.datum314.exponent Elkies28.K28Z017.datum315.exponent
    Elkies28.K28Z017.datum313.root Elkies28.K28Z017.datum314.root Elkies28.K28Z017.datum315.root
    64730 64731 64732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum313 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum313 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum313 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum314 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum314 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum314 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum315 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum315 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum315 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144425) =
      [(64730, 2), (64731, 2), (64732, 2)])

/-- Fully split scalar CSR row 144426, above 813931. -/
theorem row_144426 : ordinaryPi (FullData.A.row (144426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 813931) := ⟨Elkies28.K28Z017.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144426 : Fin 149155) 813931
    Elkies28.K28Z017.datum318.translatedRoot Elkies28.K28Z017.datum319.translatedRoot Elkies28.K28Z017.datum320.translatedRoot
    Elkies28.K28Z017.datum318.exponent Elkies28.K28Z017.datum319.exponent Elkies28.K28Z017.datum320.exponent
    Elkies28.K28Z017.datum318.root Elkies28.K28Z017.datum319.root Elkies28.K28Z017.datum320.root
    64735 64736 64737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum318 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum318 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum318 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum319 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum319 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum319 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum320 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum320 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum320 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144426) =
      [(64735, 2), (64736, 2), (64737, 2)])

/-- Fully split scalar CSR row 144427, above 814013. -/
theorem row_144427 : ordinaryPi (FullData.A.row (144427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 814013) := ⟨Elkies28.K28Z017.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144427 : Fin 149155) 814013
    Elkies28.K28Z017.datum324.translatedRoot Elkies28.K28Z017.datum325.translatedRoot Elkies28.K28Z017.datum326.translatedRoot
    Elkies28.K28Z017.datum324.exponent Elkies28.K28Z017.datum325.exponent Elkies28.K28Z017.datum326.exponent
    Elkies28.K28Z017.datum324.root Elkies28.K28Z017.datum325.root Elkies28.K28Z017.datum326.root
    64741 64742 64743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum324 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum324 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum324 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum325 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum325 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum325 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum326 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum326 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum326 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144427) =
      [(64741, 2), (64742, 2), (64743, 2)])

/-- Fully split scalar CSR row 144428, above 814213. -/
theorem row_144428 : ordinaryPi (FullData.A.row (144428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 814213) := ⟨Elkies28.K28Z017.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144428 : Fin 149155) 814213
    Elkies28.K28Z017.datum338.translatedRoot Elkies28.K28Z017.datum339.translatedRoot Elkies28.K28Z017.datum340.translatedRoot
    Elkies28.K28Z017.datum338.exponent Elkies28.K28Z017.datum339.exponent Elkies28.K28Z017.datum340.exponent
    Elkies28.K28Z017.datum338.root Elkies28.K28Z017.datum339.root Elkies28.K28Z017.datum340.root
    64755 64756 64757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum338 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum338 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum338 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum339 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum339 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum339 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum340 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum340 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum340 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144428) =
      [(64755, 2), (64756, 2), (64757, 2)])

/-- Fully split scalar CSR row 144429, above 814399. -/
theorem row_144429 : ordinaryPi (FullData.A.row (144429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 814399) := ⟨Elkies28.K28Z017.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144429 : Fin 149155) 814399
    Elkies28.K28Z017.datum347.translatedRoot Elkies28.K28Z017.datum348.translatedRoot Elkies28.K28Z017.datum349.translatedRoot
    Elkies28.K28Z017.datum347.exponent Elkies28.K28Z017.datum348.exponent Elkies28.K28Z017.datum349.exponent
    Elkies28.K28Z017.datum347.root Elkies28.K28Z017.datum348.root Elkies28.K28Z017.datum349.root
    64764 64765 64766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum347 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum347 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum347 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum348 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum348 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum348 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum349 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum349 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum349 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144429) =
      [(64764, 2), (64765, 2), (64766, 2)])

/-- Fully split scalar CSR row 144430, above 814631. -/
theorem row_144430 : ordinaryPi (FullData.A.row (144430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 814631) := ⟨Elkies28.K28Z017.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144430 : Fin 149155) 814631
    Elkies28.K28Z017.datum363.translatedRoot Elkies28.K28Z017.datum364.translatedRoot Elkies28.K28Z017.datum365.translatedRoot
    Elkies28.K28Z017.datum363.exponent Elkies28.K28Z017.datum364.exponent Elkies28.K28Z017.datum365.exponent
    Elkies28.K28Z017.datum363.root Elkies28.K28Z017.datum364.root Elkies28.K28Z017.datum365.root
    64780 64781 64782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum363 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum363 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum363 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum364 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum364 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum364 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum365 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum365 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum365 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144430) =
      [(64780, 2), (64781, 2), (64782, 2)])

/-- Fully split scalar CSR row 144431, above 814741. -/
theorem row_144431 : ordinaryPi (FullData.A.row (144431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 814741) := ⟨Elkies28.K28Z017.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144431 : Fin 149155) 814741
    Elkies28.K28Z017.datum371.translatedRoot Elkies28.K28Z017.datum372.translatedRoot Elkies28.K28Z017.datum373.translatedRoot
    Elkies28.K28Z017.datum371.exponent Elkies28.K28Z017.datum372.exponent Elkies28.K28Z017.datum373.exponent
    Elkies28.K28Z017.datum371.root Elkies28.K28Z017.datum372.root Elkies28.K28Z017.datum373.root
    64788 64789 64790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum371 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum371 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum371 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum372 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum372 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum372 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum373 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum373 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum373 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144431) =
      [(64788, 2), (64789, 2), (64790, 2)])

/-- Fully split scalar CSR row 144432, above 814747. -/
theorem row_144432 : ordinaryPi (FullData.A.row (144432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 814747) := ⟨Elkies28.K28Z017.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144432 : Fin 149155) 814747
    Elkies28.K28Z017.datum374.translatedRoot Elkies28.K28Z017.datum375.translatedRoot Elkies28.K28Z017.datum376.translatedRoot
    Elkies28.K28Z017.datum374.exponent Elkies28.K28Z017.datum375.exponent Elkies28.K28Z017.datum376.exponent
    Elkies28.K28Z017.datum374.root Elkies28.K28Z017.datum375.root Elkies28.K28Z017.datum376.root
    64791 64792 64793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum374 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum374 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum374 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum375 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum375 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum375 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum376 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum376 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum376 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144432) =
      [(64791, 2), (64792, 2), (64793, 2)])

/-- Fully split scalar CSR row 144433, above 814771. -/
theorem row_144433 : ordinaryPi (FullData.A.row (144433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 814771) := ⟨Elkies28.K28Z017.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144433 : Fin 149155) 814771
    Elkies28.K28Z017.datum378.translatedRoot Elkies28.K28Z017.datum379.translatedRoot Elkies28.K28Z017.datum380.translatedRoot
    Elkies28.K28Z017.datum378.exponent Elkies28.K28Z017.datum379.exponent Elkies28.K28Z017.datum380.exponent
    Elkies28.K28Z017.datum378.root Elkies28.K28Z017.datum379.root Elkies28.K28Z017.datum380.root
    64795 64796 64797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum378 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum378 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum378 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum379 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum379 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum379 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum380 ∈ Elkies28.K28C323.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum380 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum380 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144433) =
      [(64795, 2), (64796, 2), (64797, 2)])

/-- Fully split scalar CSR row 144434, above 814841. -/
theorem row_144434 : ordinaryPi (FullData.A.row (144434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 814841) := ⟨Elkies28.K28Z017.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144434 : Fin 149155) 814841
    Elkies28.K28Z017.datum383.translatedRoot Elkies28.K28Z017.datum384.translatedRoot Elkies28.K28Z017.datum385.translatedRoot
    Elkies28.K28Z017.datum383.exponent Elkies28.K28Z017.datum384.exponent Elkies28.K28Z017.datum385.exponent
    Elkies28.K28Z017.datum383.root Elkies28.K28Z017.datum384.root Elkies28.K28Z017.datum385.root
    64800 64801 64802
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum383 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum383 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum383 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum384 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum384 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum384 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum385 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum385 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum385 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64802, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144434) =
      [(64800, 2), (64801, 2), (64802, 2)])

/-- Fully split scalar CSR row 144435, above 814901. -/
theorem row_144435 : ordinaryPi (FullData.A.row (144435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 814901) := ⟨Elkies28.K28Z017.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144435 : Fin 149155) 814901
    Elkies28.K28Z017.datum388.translatedRoot Elkies28.K28Z017.datum389.translatedRoot Elkies28.K28Z017.datum390.translatedRoot
    Elkies28.K28Z017.datum388.exponent Elkies28.K28Z017.datum389.exponent Elkies28.K28Z017.datum390.exponent
    Elkies28.K28Z017.datum388.root Elkies28.K28Z017.datum389.root Elkies28.K28Z017.datum390.root
    64805 64806 64807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum388 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum388 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum388 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum389 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum389 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum389 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum390 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum390 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum390 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144435) =
      [(64805, 2), (64806, 2), (64807, 2)])

/-- Fully split scalar CSR row 144436, above 814943. -/
theorem row_144436 : ordinaryPi (FullData.A.row (144436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 814943) := ⟨Elkies28.K28Z017.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144436 : Fin 149155) 814943
    Elkies28.K28Z017.datum394.translatedRoot Elkies28.K28Z017.datum395.translatedRoot Elkies28.K28Z017.datum396.translatedRoot
    Elkies28.K28Z017.datum394.exponent Elkies28.K28Z017.datum395.exponent Elkies28.K28Z017.datum396.exponent
    Elkies28.K28Z017.datum394.root Elkies28.K28Z017.datum395.root Elkies28.K28Z017.datum396.root
    64811 64812 64813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum394 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum394 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum394 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum395 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum395 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum395 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum396 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum396 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum396 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144436) =
      [(64811, 2), (64812, 2), (64813, 2)])

/-- Fully split scalar CSR row 144437, above 814949. -/
theorem row_144437 : ordinaryPi (FullData.A.row (144437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 814949) := ⟨Elkies28.K28Z017.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144437 : Fin 149155) 814949
    Elkies28.K28Z017.datum397.translatedRoot Elkies28.K28Z017.datum398.translatedRoot Elkies28.K28Z017.datum399.translatedRoot
    Elkies28.K28Z017.datum397.exponent Elkies28.K28Z017.datum398.exponent Elkies28.K28Z017.datum399.exponent
    Elkies28.K28Z017.datum397.root Elkies28.K28Z017.datum398.root Elkies28.K28Z017.datum399.root
    64814 64815 64816
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum397 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum397 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum397 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum398 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum398 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum398 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum399 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum399 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum399 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64816, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144437) =
      [(64814, 2), (64815, 2), (64816, 2)])

/-- Fully split scalar CSR row 144438, above 815401. -/
theorem row_144438 : ordinaryPi (FullData.A.row (144438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 815401) := ⟨Elkies28.K28Z017.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144438 : Fin 149155) 815401
    Elkies28.K28Z017.datum416.translatedRoot Elkies28.K28Z017.datum417.translatedRoot Elkies28.K28Z017.datum418.translatedRoot
    Elkies28.K28Z017.datum416.exponent Elkies28.K28Z017.datum417.exponent Elkies28.K28Z017.datum418.exponent
    Elkies28.K28Z017.datum416.root Elkies28.K28Z017.datum417.root Elkies28.K28Z017.datum418.root
    64833 64834 64835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum416 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum416 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum416 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum417 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum417 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum417 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum418 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum418 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum418 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144438) =
      [(64833, 2), (64834, 2), (64835, 2)])

/-- Fully split scalar CSR row 144439, above 815569. -/
theorem row_144439 : ordinaryPi (FullData.A.row (144439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 815569) := ⟨Elkies28.K28Z017.datum426.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144439 : Fin 149155) 815569
    Elkies28.K28Z017.datum426.translatedRoot Elkies28.K28Z017.datum427.translatedRoot Elkies28.K28Z017.datum428.translatedRoot
    Elkies28.K28Z017.datum426.exponent Elkies28.K28Z017.datum427.exponent Elkies28.K28Z017.datum428.exponent
    Elkies28.K28Z017.datum426.root Elkies28.K28Z017.datum427.root Elkies28.K28Z017.datum428.root
    64843 64844 64845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum426 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum426 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum426 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum427 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum427 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum427 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum428 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum428 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum428 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144439) =
      [(64843, 2), (64844, 2), (64845, 2)])

/-- Fully split scalar CSR row 144440, above 815653. -/
theorem row_144440 : ordinaryPi (FullData.A.row (144440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 815653) := ⟨Elkies28.K28Z017.datum432.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144440 : Fin 149155) 815653
    Elkies28.K28Z017.datum432.translatedRoot Elkies28.K28Z017.datum433.translatedRoot Elkies28.K28Z017.datum434.translatedRoot
    Elkies28.K28Z017.datum432.exponent Elkies28.K28Z017.datum433.exponent Elkies28.K28Z017.datum434.exponent
    Elkies28.K28Z017.datum432.root Elkies28.K28Z017.datum433.root Elkies28.K28Z017.datum434.root
    64849 64850 64851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum432 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum432 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum432 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum433 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum433 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum433 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum434 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum434 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum434 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144440) =
      [(64849, 2), (64850, 2), (64851, 2)])

/-- Fully split scalar CSR row 144441, above 815693. -/
theorem row_144441 : ordinaryPi (FullData.A.row (144441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 815693) := ⟨Elkies28.K28Z017.datum436.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144441 : Fin 149155) 815693
    Elkies28.K28Z017.datum436.translatedRoot Elkies28.K28Z017.datum437.translatedRoot Elkies28.K28Z017.datum438.translatedRoot
    Elkies28.K28Z017.datum436.exponent Elkies28.K28Z017.datum437.exponent Elkies28.K28Z017.datum438.exponent
    Elkies28.K28Z017.datum436.root Elkies28.K28Z017.datum437.root Elkies28.K28Z017.datum438.root
    64853 64854 64855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum436 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum436 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum436 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum437 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum437 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum437 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum438 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum438 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum438 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144441) =
      [(64853, 2), (64854, 2), (64855, 2)])

/-- Fully split scalar CSR row 144442, above 815809. -/
theorem row_144442 : ordinaryPi (FullData.A.row (144442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 815809) := ⟨Elkies28.K28Z017.datum440.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144442 : Fin 149155) 815809
    Elkies28.K28Z017.datum440.translatedRoot Elkies28.K28Z017.datum441.translatedRoot Elkies28.K28Z017.datum442.translatedRoot
    Elkies28.K28Z017.datum440.exponent Elkies28.K28Z017.datum441.exponent Elkies28.K28Z017.datum442.exponent
    Elkies28.K28Z017.datum440.root Elkies28.K28Z017.datum441.root Elkies28.K28Z017.datum442.root
    64857 64858 64859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum440 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum440 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum440 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum441 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum441 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum441 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum442 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum442 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum442 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144442) =
      [(64857, 2), (64858, 2), (64859, 2)])

/-- Fully split scalar CSR row 144443, above 815821. -/
theorem row_144443 : ordinaryPi (FullData.A.row (144443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 815821) := ⟨Elkies28.K28Z017.datum444.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144443 : Fin 149155) 815821
    Elkies28.K28Z017.datum444.translatedRoot Elkies28.K28Z017.datum445.translatedRoot Elkies28.K28Z017.datum446.translatedRoot
    Elkies28.K28Z017.datum444.exponent Elkies28.K28Z017.datum445.exponent Elkies28.K28Z017.datum446.exponent
    Elkies28.K28Z017.datum444.root Elkies28.K28Z017.datum445.root Elkies28.K28Z017.datum446.root
    64861 64862 64863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum444 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum444 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum444 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum445 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum445 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum445 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum446 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum446 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum446 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144443) =
      [(64861, 2), (64862, 2), (64863, 2)])

/-- Fully split scalar CSR row 144444, above 815963. -/
theorem row_144444 : ordinaryPi (FullData.A.row (144444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 815963) := ⟨Elkies28.K28Z017.datum453.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144444 : Fin 149155) 815963
    Elkies28.K28Z017.datum453.translatedRoot Elkies28.K28Z017.datum454.translatedRoot Elkies28.K28Z017.datum455.translatedRoot
    Elkies28.K28Z017.datum453.exponent Elkies28.K28Z017.datum454.exponent Elkies28.K28Z017.datum455.exponent
    Elkies28.K28Z017.datum453.root Elkies28.K28Z017.datum454.root Elkies28.K28Z017.datum455.root
    64870 64871 64872
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum453 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum453 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum453 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum454 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum454 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum454 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum455 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum455 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum455 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64872, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144444) =
      [(64870, 2), (64871, 2), (64872, 2)])

/-- Fully split scalar CSR row 144445, above 816019. -/
theorem row_144445 : ordinaryPi (FullData.A.row (144445 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 816019) := ⟨Elkies28.K28Z017.datum458.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144445 : Fin 149155) 816019
    Elkies28.K28Z017.datum458.translatedRoot Elkies28.K28Z017.datum459.translatedRoot Elkies28.K28Z017.datum460.translatedRoot
    Elkies28.K28Z017.datum458.exponent Elkies28.K28Z017.datum459.exponent Elkies28.K28Z017.datum460.exponent
    Elkies28.K28Z017.datum458.root Elkies28.K28Z017.datum459.root Elkies28.K28Z017.datum460.root
    64875 64876 64877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum458 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum458 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum458 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum459 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum459 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum459 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum460 ∈ Elkies28.K28C324.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum460 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum460 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144445) =
      [(64875, 2), (64876, 2), (64877, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
