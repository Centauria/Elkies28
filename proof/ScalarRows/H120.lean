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
/-- Fully split scalar CSR row 145646, above 909401. -/
theorem row_145646 : ordinaryPi (FullData.A.row (145646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909401) := ⟨Elkies28.K28Z024.datum461.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145646 : Fin 149155) 909401
    Elkies28.K28Z024.datum461.translatedRoot Elkies28.K28Z024.datum462.translatedRoot Elkies28.K28Z024.datum463.translatedRoot
    Elkies28.K28Z024.datum461.exponent Elkies28.K28Z024.datum462.exponent Elkies28.K28Z024.datum463.exponent
    Elkies28.K28Z024.datum461.root Elkies28.K28Z024.datum462.root Elkies28.K28Z024.datum463.root
    71878 71879 71880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum461 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum461 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum461 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum462 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum462 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum462 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum463 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum463 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum463 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145646) =
      [(71878, 2), (71879, 2), (71880, 2)])

/-- Fully split scalar CSR row 145647, above 909463. -/
theorem row_145647 : ordinaryPi (FullData.A.row (145647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909463) := ⟨Elkies28.K28Z024.datum467.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145647 : Fin 149155) 909463
    Elkies28.K28Z024.datum467.translatedRoot Elkies28.K28Z024.datum468.translatedRoot Elkies28.K28Z024.datum469.translatedRoot
    Elkies28.K28Z024.datum467.exponent Elkies28.K28Z024.datum468.exponent Elkies28.K28Z024.datum469.exponent
    Elkies28.K28Z024.datum467.root Elkies28.K28Z024.datum468.root Elkies28.K28Z024.datum469.root
    71884 71885 71886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum467 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum467 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum467 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum468 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum468 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum468 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum469 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum469 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum469 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145647) =
      [(71884, 2), (71885, 2), (71886, 2)])

/-- Fully split scalar CSR row 145648, above 909547. -/
theorem row_145648 : ordinaryPi (FullData.A.row (145648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909547) := ⟨Elkies28.K28Z024.datum471.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145648 : Fin 149155) 909547
    Elkies28.K28Z024.datum471.translatedRoot Elkies28.K28Z024.datum472.translatedRoot Elkies28.K28Z024.datum473.translatedRoot
    Elkies28.K28Z024.datum471.exponent Elkies28.K28Z024.datum472.exponent Elkies28.K28Z024.datum473.exponent
    Elkies28.K28Z024.datum471.root Elkies28.K28Z024.datum472.root Elkies28.K28Z024.datum473.root
    71888 71889 71890
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum471 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum471 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum471 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum472 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum472 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum472 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum473 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum473 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum473 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71890, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145648) =
      [(71888, 2), (71889, 2), (71890, 2)])

/-- Fully split scalar CSR row 145649, above 909611. -/
theorem row_145649 : ordinaryPi (FullData.A.row (145649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909611) := ⟨Elkies28.K28Z024.datum474.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145649 : Fin 149155) 909611
    Elkies28.K28Z024.datum474.translatedRoot Elkies28.K28Z024.datum475.translatedRoot Elkies28.K28Z024.datum476.translatedRoot
    Elkies28.K28Z024.datum474.exponent Elkies28.K28Z024.datum475.exponent Elkies28.K28Z024.datum476.exponent
    Elkies28.K28Z024.datum474.root Elkies28.K28Z024.datum475.root Elkies28.K28Z024.datum476.root
    71891 71892 71893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum474 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum474 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum474 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum475 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum475 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum475 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum476 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum476 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum476 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145649) =
      [(71891, 2), (71892, 2), (71893, 2)])

/-- Fully split scalar CSR row 145650, above 909679. -/
theorem row_145650 : ordinaryPi (FullData.A.row (145650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909679) := ⟨Elkies28.K28Z024.datum478.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145650 : Fin 149155) 909679
    Elkies28.K28Z024.datum478.translatedRoot Elkies28.K28Z024.datum479.translatedRoot Elkies28.K28Z024.datum480.translatedRoot
    Elkies28.K28Z024.datum478.exponent Elkies28.K28Z024.datum479.exponent Elkies28.K28Z024.datum480.exponent
    Elkies28.K28Z024.datum478.root Elkies28.K28Z024.datum479.root Elkies28.K28Z024.datum480.root
    71895 71896 71897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum478 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum478 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum478 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum479 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum479 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum479 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum480 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum480 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum480 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145650) =
      [(71895, 2), (71896, 2), (71897, 2)])

/-- Fully split scalar CSR row 145651, above 909683. -/
theorem row_145651 : ordinaryPi (FullData.A.row (145651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909683) := ⟨Elkies28.K28Z024.datum481.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145651 : Fin 149155) 909683
    Elkies28.K28Z024.datum481.translatedRoot Elkies28.K28Z024.datum482.translatedRoot Elkies28.K28Z024.datum483.translatedRoot
    Elkies28.K28Z024.datum481.exponent Elkies28.K28Z024.datum482.exponent Elkies28.K28Z024.datum483.exponent
    Elkies28.K28Z024.datum481.root Elkies28.K28Z024.datum482.root Elkies28.K28Z024.datum483.root
    71898 71899 71900
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum481 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum481 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum481 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum482 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum482 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum482 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum483 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum483 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum483 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71900, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145651) =
      [(71898, 2), (71899, 2), (71900, 2)])

/-- Fully split scalar CSR row 145652, above 909787. -/
theorem row_145652 : ordinaryPi (FullData.A.row (145652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909787) := ⟨Elkies28.K28Z024.datum490.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145652 : Fin 149155) 909787
    Elkies28.K28Z024.datum490.translatedRoot Elkies28.K28Z024.datum491.translatedRoot Elkies28.K28Z024.datum492.translatedRoot
    Elkies28.K28Z024.datum490.exponent Elkies28.K28Z024.datum491.exponent Elkies28.K28Z024.datum492.exponent
    Elkies28.K28Z024.datum490.root Elkies28.K28Z024.datum491.root Elkies28.K28Z024.datum492.root
    71907 71908 71909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum490 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum490 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum490 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum491 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum491 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum491 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum492 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum492 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum492 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145652) =
      [(71907, 2), (71908, 2), (71909, 2)])

/-- Fully split scalar CSR row 145653, above 909803. -/
theorem row_145653 : ordinaryPi (FullData.A.row (145653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909803) := ⟨Elkies28.K28Z024.datum493.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145653 : Fin 149155) 909803
    Elkies28.K28Z024.datum493.translatedRoot Elkies28.K28Z024.datum494.translatedRoot Elkies28.K28Z024.datum495.translatedRoot
    Elkies28.K28Z024.datum493.exponent Elkies28.K28Z024.datum494.exponent Elkies28.K28Z024.datum495.exponent
    Elkies28.K28Z024.datum493.root Elkies28.K28Z024.datum494.root Elkies28.K28Z024.datum495.root
    71910 71911 71912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum493 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum493 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum493 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum494 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum494 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum494 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum495 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum495 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum495 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145653) =
      [(71910, 2), (71911, 2), (71912, 2)])

/-- Fully split scalar CSR row 145654, above 909889. -/
theorem row_145654 : ordinaryPi (FullData.A.row (145654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909889) := ⟨Elkies28.K28Z024.datum500.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145654 : Fin 149155) 909889
    Elkies28.K28Z024.datum500.translatedRoot Elkies28.K28Z024.datum501.translatedRoot Elkies28.K28Z024.datum502.translatedRoot
    Elkies28.K28Z024.datum500.exponent Elkies28.K28Z024.datum501.exponent Elkies28.K28Z024.datum502.exponent
    Elkies28.K28Z024.datum500.root Elkies28.K28Z024.datum501.root Elkies28.K28Z024.datum502.root
    71917 71918 71919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum500 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum500 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum500 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum501 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum501 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum501 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum502 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum502 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum502 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145654) =
      [(71917, 2), (71918, 2), (71919, 2)])

/-- Fully split scalar CSR row 145655, above 909911. -/
theorem row_145655 : ordinaryPi (FullData.A.row (145655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909911) := ⟨Elkies28.K28Z024.datum506.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145655 : Fin 149155) 909911
    Elkies28.K28Z024.datum506.translatedRoot Elkies28.K28Z024.datum507.translatedRoot Elkies28.K28Z024.datum508.translatedRoot
    Elkies28.K28Z024.datum506.exponent Elkies28.K28Z024.datum507.exponent Elkies28.K28Z024.datum508.exponent
    Elkies28.K28Z024.datum506.root Elkies28.K28Z024.datum507.root Elkies28.K28Z024.datum508.root
    71923 71924 71925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum506 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum506 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum506 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum507 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum507 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum507 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum508 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum508 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum508 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145655) =
      [(71923, 2), (71924, 2), (71925, 2)])

/-- Fully split scalar CSR row 145656, above 909971. -/
theorem row_145656 : ordinaryPi (FullData.A.row (145656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 909971) := ⟨Elkies28.K28Z024.datum510.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145656 : Fin 149155) 909971
    Elkies28.K28Z024.datum510.translatedRoot Elkies28.K28Z024.datum511.translatedRoot Elkies28.K28Z024.datum512.translatedRoot
    Elkies28.K28Z024.datum510.exponent Elkies28.K28Z024.datum511.exponent Elkies28.K28Z024.datum512.exponent
    Elkies28.K28Z024.datum510.root Elkies28.K28Z024.datum511.root Elkies28.K28Z024.datum512.root
    71927 71928 71929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum510 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum510 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum510 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum511 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum511 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum511 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum512 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum512 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum512 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145656) =
      [(71927, 2), (71928, 2), (71929, 2)])

/-- Fully split scalar CSR row 145657, above 910031. -/
theorem row_145657 : ordinaryPi (FullData.A.row (145657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 910031) := ⟨Elkies28.K28Z024.datum516.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145657 : Fin 149155) 910031
    Elkies28.K28Z024.datum516.translatedRoot Elkies28.K28Z024.datum517.translatedRoot Elkies28.K28Z024.datum518.translatedRoot
    Elkies28.K28Z024.datum516.exponent Elkies28.K28Z024.datum517.exponent Elkies28.K28Z024.datum518.exponent
    Elkies28.K28Z024.datum516.root Elkies28.K28Z024.datum517.root Elkies28.K28Z024.datum518.root
    71933 71934 71935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum516 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum516 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum516 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum517 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum517 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum517 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum518 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum518 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum518 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145657) =
      [(71933, 2), (71934, 2), (71935, 2)])

/-- Fully split scalar CSR row 145658, above 910099. -/
theorem row_145658 : ordinaryPi (FullData.A.row (145658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 910099) := ⟨Elkies28.K28Z024.datum520.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145658 : Fin 149155) 910099
    Elkies28.K28Z024.datum520.translatedRoot Elkies28.K28Z024.datum521.translatedRoot Elkies28.K28Z024.datum522.translatedRoot
    Elkies28.K28Z024.datum520.exponent Elkies28.K28Z024.datum521.exponent Elkies28.K28Z024.datum522.exponent
    Elkies28.K28Z024.datum520.root Elkies28.K28Z024.datum521.root Elkies28.K28Z024.datum522.root
    71937 71938 71939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum520 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum520 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum520 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum521 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum521 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum521 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum522 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum522 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum522 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145658) =
      [(71937, 2), (71938, 2), (71939, 2)])

/-- Fully split scalar CSR row 145659, above 910177. -/
theorem row_145659 : ordinaryPi (FullData.A.row (145659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 910177) := ⟨Elkies28.K28Z024.datum528.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145659 : Fin 149155) 910177
    Elkies28.K28Z024.datum528.translatedRoot Elkies28.K28Z024.datum529.translatedRoot Elkies28.K28Z024.datum530.translatedRoot
    Elkies28.K28Z024.datum528.exponent Elkies28.K28Z024.datum529.exponent Elkies28.K28Z024.datum530.exponent
    Elkies28.K28Z024.datum528.root Elkies28.K28Z024.datum529.root Elkies28.K28Z024.datum530.root
    71945 71946 71947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum528 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum528 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum528 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum529 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum529 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum529 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum530 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum530 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum530 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145659) =
      [(71945, 2), (71946, 2), (71947, 2)])

/-- Fully split scalar CSR row 145660, above 910307. -/
theorem row_145660 : ordinaryPi (FullData.A.row (145660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 910307) := ⟨Elkies28.K28Z024.datum536.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145660 : Fin 149155) 910307
    Elkies28.K28Z024.datum536.translatedRoot Elkies28.K28Z024.datum537.translatedRoot Elkies28.K28Z024.datum538.translatedRoot
    Elkies28.K28Z024.datum536.exponent Elkies28.K28Z024.datum537.exponent Elkies28.K28Z024.datum538.exponent
    Elkies28.K28Z024.datum536.root Elkies28.K28Z024.datum537.root Elkies28.K28Z024.datum538.root
    71953 71954 71955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum536 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum536 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum536 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum537 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum537 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum537 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum538 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum538 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum538 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145660) =
      [(71953, 2), (71954, 2), (71955, 2)])

/-- Fully split scalar CSR row 145661, above 910451. -/
theorem row_145661 : ordinaryPi (FullData.A.row (145661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 910451) := ⟨Elkies28.K28Z024.datum542.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145661 : Fin 149155) 910451
    Elkies28.K28Z024.datum542.translatedRoot Elkies28.K28Z024.datum543.translatedRoot Elkies28.K28Z024.datum544.translatedRoot
    Elkies28.K28Z024.datum542.exponent Elkies28.K28Z024.datum543.exponent Elkies28.K28Z024.datum544.exponent
    Elkies28.K28Z024.datum542.root Elkies28.K28Z024.datum543.root Elkies28.K28Z024.datum544.root
    71959 71960 71961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum542 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum542 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum542 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum543 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum543 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum543 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum544 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum544 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum544 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145661) =
      [(71959, 2), (71960, 2), (71961, 2)])

/-- Fully split scalar CSR row 145662, above 910471. -/
theorem row_145662 : ordinaryPi (FullData.A.row (145662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 910471) := ⟨Elkies28.K28Z024.datum545.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145662 : Fin 149155) 910471
    Elkies28.K28Z024.datum545.translatedRoot Elkies28.K28Z024.datum546.translatedRoot Elkies28.K28Z024.datum547.translatedRoot
    Elkies28.K28Z024.datum545.exponent Elkies28.K28Z024.datum546.exponent Elkies28.K28Z024.datum547.exponent
    Elkies28.K28Z024.datum545.root Elkies28.K28Z024.datum546.root Elkies28.K28Z024.datum547.root
    71962 71963 71964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum545 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum545 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum545 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum546 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum546 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum546 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum547 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum547 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum547 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145662) =
      [(71962, 2), (71963, 2), (71964, 2)])

/-- Fully split scalar CSR row 145663, above 910631. -/
theorem row_145663 : ordinaryPi (FullData.A.row (145663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 910631) := ⟨Elkies28.K28Z024.datum554.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145663 : Fin 149155) 910631
    Elkies28.K28Z024.datum554.translatedRoot Elkies28.K28Z024.datum555.translatedRoot Elkies28.K28Z024.datum556.translatedRoot
    Elkies28.K28Z024.datum554.exponent Elkies28.K28Z024.datum555.exponent Elkies28.K28Z024.datum556.exponent
    Elkies28.K28Z024.datum554.root Elkies28.K28Z024.datum555.root Elkies28.K28Z024.datum556.root
    71971 71972 71973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum554 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum554 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum554 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum555 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum555 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum555 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum556 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum556 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum556 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145663) =
      [(71971, 2), (71972, 2), (71973, 2)])

/-- Fully split scalar CSR row 145664, above 910691. -/
theorem row_145664 : ordinaryPi (FullData.A.row (145664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 910691) := ⟨Elkies28.K28Z024.datum558.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145664 : Fin 149155) 910691
    Elkies28.K28Z024.datum558.translatedRoot Elkies28.K28Z024.datum559.translatedRoot Elkies28.K28Z024.datum560.translatedRoot
    Elkies28.K28Z024.datum558.exponent Elkies28.K28Z024.datum559.exponent Elkies28.K28Z024.datum560.exponent
    Elkies28.K28Z024.datum558.root Elkies28.K28Z024.datum559.root Elkies28.K28Z024.datum560.root
    71975 71976 71977
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum558 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum558 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum558 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum559 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum559 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum559 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum560 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum560 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum560 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71977, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145664) =
      [(71975, 2), (71976, 2), (71977, 2)])

/-- Fully split scalar CSR row 145665, above 910747. -/
theorem row_145665 : ordinaryPi (FullData.A.row (145665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 910747) := ⟨Elkies28.K28Z024.datum561.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145665 : Fin 149155) 910747
    Elkies28.K28Z024.datum561.translatedRoot Elkies28.K28Z024.datum562.translatedRoot Elkies28.K28Z024.datum563.translatedRoot
    Elkies28.K28Z024.datum561.exponent Elkies28.K28Z024.datum562.exponent Elkies28.K28Z024.datum563.exponent
    Elkies28.K28Z024.datum561.root Elkies28.K28Z024.datum562.root Elkies28.K28Z024.datum563.root
    71978 71979 71980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum561 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum561 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum561 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum562 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum562 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum562 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum563 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum563 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum563 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145665) =
      [(71978, 2), (71979, 2), (71980, 2)])

/-- Fully split scalar CSR row 145666, above 910817. -/
theorem row_145666 : ordinaryPi (FullData.A.row (145666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 910817) := ⟨Elkies28.K28Z024.datum568.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145666 : Fin 149155) 910817
    Elkies28.K28Z024.datum568.translatedRoot Elkies28.K28Z024.datum569.translatedRoot Elkies28.K28Z024.datum570.translatedRoot
    Elkies28.K28Z024.datum568.exponent Elkies28.K28Z024.datum569.exponent Elkies28.K28Z024.datum570.exponent
    Elkies28.K28Z024.datum568.root Elkies28.K28Z024.datum569.root Elkies28.K28Z024.datum570.root
    71985 71986 71987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum568 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum568 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum568 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum569 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum569 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum569 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum570 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum570 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum570 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145666) =
      [(71985, 2), (71986, 2), (71987, 2)])

/-- Fully split scalar CSR row 145667, above 910939. -/
theorem row_145667 : ordinaryPi (FullData.A.row (145667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 910939) := ⟨Elkies28.K28Z024.datum574.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145667 : Fin 149155) 910939
    Elkies28.K28Z024.datum574.translatedRoot Elkies28.K28Z024.datum575.translatedRoot Elkies28.K28Z024.datum576.translatedRoot
    Elkies28.K28Z024.datum574.exponent Elkies28.K28Z024.datum575.exponent Elkies28.K28Z024.datum576.exponent
    Elkies28.K28Z024.datum574.root Elkies28.K28Z024.datum575.root Elkies28.K28Z024.datum576.root
    71991 71992 71993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum574 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum574 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum574 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum575 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum575 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum575 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum576 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum576 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum576 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145667) =
      [(71991, 2), (71992, 2), (71993, 2)])

/-- Fully split scalar CSR row 145668, above 911023. -/
theorem row_145668 : ordinaryPi (FullData.A.row (145668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 911023) := ⟨Elkies28.K28Z024.datum580.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145668 : Fin 149155) 911023
    Elkies28.K28Z024.datum580.translatedRoot Elkies28.K28Z024.datum581.translatedRoot Elkies28.K28Z024.datum582.translatedRoot
    Elkies28.K28Z024.datum580.exponent Elkies28.K28Z024.datum581.exponent Elkies28.K28Z024.datum582.exponent
    Elkies28.K28Z024.datum580.root Elkies28.K28Z024.datum581.root Elkies28.K28Z024.datum582.root
    71997 71998 71999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum580 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum580 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum580 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum581 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum581 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum581 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum582 ∈ Elkies28.K28C359.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum582 ∈ Elkies28.K28T00N044.rawData := by
        rw [Elkies28.K28T00N044.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum582 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨71999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145668) =
      [(71997, 2), (71998, 2), (71999, 2)])

/-- Fully split scalar CSR row 145669, above 911033. -/
theorem row_145669 : ordinaryPi (FullData.A.row (145669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 911033) := ⟨Elkies28.K28Z024.datum583.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145669 : Fin 149155) 911033
    Elkies28.K28Z024.datum583.translatedRoot Elkies28.K28Z024.datum584.translatedRoot Elkies28.K28Z024.datum585.translatedRoot
    Elkies28.K28Z024.datum583.exponent Elkies28.K28Z024.datum584.exponent Elkies28.K28Z024.datum585.exponent
    Elkies28.K28Z024.datum583.root Elkies28.K28Z024.datum584.root Elkies28.K28Z024.datum585.root
    72000 72001 72002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum583 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum583 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum583 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum584 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum584 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum584 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum585 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum585 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum585 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145669) =
      [(72000, 2), (72001, 2), (72002, 2)])

/-- Fully split scalar CSR row 145670, above 911101. -/
theorem row_145670 : ordinaryPi (FullData.A.row (145670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 911101) := ⟨Elkies28.K28Z024.datum590.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145670 : Fin 149155) 911101
    Elkies28.K28Z024.datum590.translatedRoot Elkies28.K28Z024.datum591.translatedRoot Elkies28.K28Z024.datum592.translatedRoot
    Elkies28.K28Z024.datum590.exponent Elkies28.K28Z024.datum591.exponent Elkies28.K28Z024.datum592.exponent
    Elkies28.K28Z024.datum590.root Elkies28.K28Z024.datum591.root Elkies28.K28Z024.datum592.root
    72007 72008 72009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum590 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum590 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum590 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum591 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum591 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum591 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum592 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum592 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum592 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145670) =
      [(72007, 2), (72008, 2), (72009, 2)])

/-- Fully split scalar CSR row 145671, above 911159. -/
theorem row_145671 : ordinaryPi (FullData.A.row (145671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 911159) := ⟨Elkies28.K28Z024.datum596.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145671 : Fin 149155) 911159
    Elkies28.K28Z024.datum596.translatedRoot Elkies28.K28Z024.datum597.translatedRoot Elkies28.K28Z024.datum598.translatedRoot
    Elkies28.K28Z024.datum596.exponent Elkies28.K28Z024.datum597.exponent Elkies28.K28Z024.datum598.exponent
    Elkies28.K28Z024.datum596.root Elkies28.K28Z024.datum597.root Elkies28.K28Z024.datum598.root
    72013 72014 72015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum596 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum596 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum596 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum597 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum597 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum597 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum598 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum598 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum598 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145671) =
      [(72013, 2), (72014, 2), (72015, 2)])

/-- Fully split scalar CSR row 145672, above 911171. -/
theorem row_145672 : ordinaryPi (FullData.A.row (145672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 911171) := ⟨Elkies28.K28Z024.datum600.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145672 : Fin 149155) 911171
    Elkies28.K28Z024.datum600.translatedRoot Elkies28.K28Z024.datum601.translatedRoot Elkies28.K28Z024.datum602.translatedRoot
    Elkies28.K28Z024.datum600.exponent Elkies28.K28Z024.datum601.exponent Elkies28.K28Z024.datum602.exponent
    Elkies28.K28Z024.datum600.root Elkies28.K28Z024.datum601.root Elkies28.K28Z024.datum602.root
    72017 72018 72019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum600 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum600 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum600 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum601 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum601 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum601 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum602 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum602 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum602 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145672) =
      [(72017, 2), (72018, 2), (72019, 2)])

/-- Fully split scalar CSR row 145673, above 911173. -/
theorem row_145673 : ordinaryPi (FullData.A.row (145673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 911173) := ⟨Elkies28.K28Z024.datum603.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145673 : Fin 149155) 911173
    Elkies28.K28Z024.datum603.translatedRoot Elkies28.K28Z024.datum604.translatedRoot Elkies28.K28Z024.datum605.translatedRoot
    Elkies28.K28Z024.datum603.exponent Elkies28.K28Z024.datum604.exponent Elkies28.K28Z024.datum605.exponent
    Elkies28.K28Z024.datum603.root Elkies28.K28Z024.datum604.root Elkies28.K28Z024.datum605.root
    72020 72021 72022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum603 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum603 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum603 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum604 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum604 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum604 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum605 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum605 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum605 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145673) =
      [(72020, 2), (72021, 2), (72022, 2)])

/-- Fully split scalar CSR row 145674, above 911227. -/
theorem row_145674 : ordinaryPi (FullData.A.row (145674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 911227) := ⟨Elkies28.K28Z024.datum607.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145674 : Fin 149155) 911227
    Elkies28.K28Z024.datum607.translatedRoot Elkies28.K28Z024.datum608.translatedRoot Elkies28.K28Z024.datum609.translatedRoot
    Elkies28.K28Z024.datum607.exponent Elkies28.K28Z024.datum608.exponent Elkies28.K28Z024.datum609.exponent
    Elkies28.K28Z024.datum607.root Elkies28.K28Z024.datum608.root Elkies28.K28Z024.datum609.root
    72024 72025 72026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum607 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum607 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum607 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum608 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum608 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum608 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum609 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum609 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum609 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145674) =
      [(72024, 2), (72025, 2), (72026, 2)])

/-- Fully split scalar CSR row 145675, above 911311. -/
theorem row_145675 : ordinaryPi (FullData.A.row (145675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 911311) := ⟨Elkies28.K28Z024.datum616.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145675 : Fin 149155) 911311
    Elkies28.K28Z024.datum616.translatedRoot Elkies28.K28Z024.datum617.translatedRoot Elkies28.K28Z024.datum618.translatedRoot
    Elkies28.K28Z024.datum616.exponent Elkies28.K28Z024.datum617.exponent Elkies28.K28Z024.datum618.exponent
    Elkies28.K28Z024.datum616.root Elkies28.K28Z024.datum617.root Elkies28.K28Z024.datum618.root
    72033 72034 72035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum616 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum616 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum616 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum617 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum617 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum617 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum618 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum618 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum618 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145675) =
      [(72033, 2), (72034, 2), (72035, 2)])

/-- Fully split scalar CSR row 145676, above 911341. -/
theorem row_145676 : ordinaryPi (FullData.A.row (145676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 911341) := ⟨Elkies28.K28Z024.datum621.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145676 : Fin 149155) 911341
    Elkies28.K28Z024.datum621.translatedRoot Elkies28.K28Z024.datum622.translatedRoot Elkies28.K28Z024.datum623.translatedRoot
    Elkies28.K28Z024.datum621.exponent Elkies28.K28Z024.datum622.exponent Elkies28.K28Z024.datum623.exponent
    Elkies28.K28Z024.datum621.root Elkies28.K28Z024.datum622.root Elkies28.K28Z024.datum623.root
    72038 72039 72040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum621 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum621 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum621 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum622 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum622 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum622 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum623 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum623 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum623 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145676) =
      [(72038, 2), (72039, 2), (72040, 2)])

/-- Fully split scalar CSR row 145677, above 911413. -/
theorem row_145677 : ordinaryPi (FullData.A.row (145677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 911413) := ⟨Elkies28.K28Z024.datum625.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145677 : Fin 149155) 911413
    Elkies28.K28Z024.datum625.translatedRoot Elkies28.K28Z024.datum626.translatedRoot Elkies28.K28Z024.datum627.translatedRoot
    Elkies28.K28Z024.datum625.exponent Elkies28.K28Z024.datum626.exponent Elkies28.K28Z024.datum627.exponent
    Elkies28.K28Z024.datum625.root Elkies28.K28Z024.datum626.root Elkies28.K28Z024.datum627.root
    72042 72043 72044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum625 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum625 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum625 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum626 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum626 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum626 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum627 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum627 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum627 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145677) =
      [(72042, 2), (72043, 2), (72044, 2)])

/-- Fully split scalar CSR row 145678, above 911549. -/
theorem row_145678 : ordinaryPi (FullData.A.row (145678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 911549) := ⟨Elkies28.K28Z024.datum630.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145678 : Fin 149155) 911549
    Elkies28.K28Z024.datum630.translatedRoot Elkies28.K28Z024.datum631.translatedRoot Elkies28.K28Z024.datum632.translatedRoot
    Elkies28.K28Z024.datum630.exponent Elkies28.K28Z024.datum631.exponent Elkies28.K28Z024.datum632.exponent
    Elkies28.K28Z024.datum630.root Elkies28.K28Z024.datum631.root Elkies28.K28Z024.datum632.root
    72047 72048 72049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum630 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum630 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum630 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum631 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum631 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum631 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum632 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum632 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum632 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145678) =
      [(72047, 2), (72048, 2), (72049, 2)])

/-- Fully split scalar CSR row 145679, above 911683. -/
theorem row_145679 : ordinaryPi (FullData.A.row (145679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 911683) := ⟨Elkies28.K28Z024.datum636.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145679 : Fin 149155) 911683
    Elkies28.K28Z024.datum636.translatedRoot Elkies28.K28Z024.datum637.translatedRoot Elkies28.K28Z024.datum638.translatedRoot
    Elkies28.K28Z024.datum636.exponent Elkies28.K28Z024.datum637.exponent Elkies28.K28Z024.datum638.exponent
    Elkies28.K28Z024.datum636.root Elkies28.K28Z024.datum637.root Elkies28.K28Z024.datum638.root
    72053 72054 72055
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum636 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum636 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum636 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum637 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum637 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum637 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum638 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum638 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum638 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72055, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145679) =
      [(72053, 2), (72054, 2), (72055, 2)])

/-- Fully split scalar CSR row 145680, above 912031. -/
theorem row_145680 : ordinaryPi (FullData.A.row (145680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912031) := ⟨Elkies28.K28Z024.datum652.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145680 : Fin 149155) 912031
    Elkies28.K28Z024.datum652.translatedRoot Elkies28.K28Z024.datum653.translatedRoot Elkies28.K28Z024.datum654.translatedRoot
    Elkies28.K28Z024.datum652.exponent Elkies28.K28Z024.datum653.exponent Elkies28.K28Z024.datum654.exponent
    Elkies28.K28Z024.datum652.root Elkies28.K28Z024.datum653.root Elkies28.K28Z024.datum654.root
    72069 72070 72071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum652 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum652 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum652 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum653 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum653 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum653 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum654 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum654 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum654 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145680) =
      [(72069, 2), (72070, 2), (72071, 2)])

/-- Fully split scalar CSR row 145681, above 912047. -/
theorem row_145681 : ordinaryPi (FullData.A.row (145681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912047) := ⟨Elkies28.K28Z024.datum655.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145681 : Fin 149155) 912047
    Elkies28.K28Z024.datum655.translatedRoot Elkies28.K28Z024.datum656.translatedRoot Elkies28.K28Z024.datum657.translatedRoot
    Elkies28.K28Z024.datum655.exponent Elkies28.K28Z024.datum656.exponent Elkies28.K28Z024.datum657.exponent
    Elkies28.K28Z024.datum655.root Elkies28.K28Z024.datum656.root Elkies28.K28Z024.datum657.root
    72072 72073 72074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum655 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum655 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum655 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum656 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum656 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum656 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum657 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum657 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum657 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145681) =
      [(72072, 2), (72073, 2), (72074, 2)])

/-- Fully split scalar CSR row 145682, above 912053. -/
theorem row_145682 : ordinaryPi (FullData.A.row (145682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912053) := ⟨Elkies28.K28Z024.datum659.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145682 : Fin 149155) 912053
    Elkies28.K28Z024.datum659.translatedRoot Elkies28.K28Z024.datum660.translatedRoot Elkies28.K28Z024.datum661.translatedRoot
    Elkies28.K28Z024.datum659.exponent Elkies28.K28Z024.datum660.exponent Elkies28.K28Z024.datum661.exponent
    Elkies28.K28Z024.datum659.root Elkies28.K28Z024.datum660.root Elkies28.K28Z024.datum661.root
    72076 72077 72078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum659 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum659 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum659 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum660 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum660 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum660 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum661 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum661 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum661 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145682) =
      [(72076, 2), (72077, 2), (72078, 2)])

/-- Fully split scalar CSR row 145683, above 912089. -/
theorem row_145683 : ordinaryPi (FullData.A.row (145683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912089) := ⟨Elkies28.K28Z024.datum664.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145683 : Fin 149155) 912089
    Elkies28.K28Z024.datum664.translatedRoot Elkies28.K28Z024.datum665.translatedRoot Elkies28.K28Z024.datum666.translatedRoot
    Elkies28.K28Z024.datum664.exponent Elkies28.K28Z024.datum665.exponent Elkies28.K28Z024.datum666.exponent
    Elkies28.K28Z024.datum664.root Elkies28.K28Z024.datum665.root Elkies28.K28Z024.datum666.root
    72081 72082 72083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum664 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum664 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum664 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum665 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum665 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum665 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum666 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum666 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum666 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145683) =
      [(72081, 2), (72082, 2), (72083, 2)])

/-- Fully split scalar CSR row 145684, above 912173. -/
theorem row_145684 : ordinaryPi (FullData.A.row (145684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912173) := ⟨Elkies28.K28Z024.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145684 : Fin 149155) 912173
    Elkies28.K28Z024.datum668.translatedRoot Elkies28.K28Z024.datum669.translatedRoot Elkies28.K28Z024.datum670.translatedRoot
    Elkies28.K28Z024.datum668.exponent Elkies28.K28Z024.datum669.exponent Elkies28.K28Z024.datum670.exponent
    Elkies28.K28Z024.datum668.root Elkies28.K28Z024.datum669.root Elkies28.K28Z024.datum670.root
    72085 72086 72087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum668 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum668 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum668 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum669 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum669 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum669 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum670 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum670 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum670 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145684) =
      [(72085, 2), (72086, 2), (72087, 2)])

/-- Fully split scalar CSR row 145685, above 912239. -/
theorem row_145685 : ordinaryPi (FullData.A.row (145685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912239) := ⟨Elkies28.K28Z024.datum674.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145685 : Fin 149155) 912239
    Elkies28.K28Z024.datum674.translatedRoot Elkies28.K28Z024.datum675.translatedRoot Elkies28.K28Z024.datum676.translatedRoot
    Elkies28.K28Z024.datum674.exponent Elkies28.K28Z024.datum675.exponent Elkies28.K28Z024.datum676.exponent
    Elkies28.K28Z024.datum674.root Elkies28.K28Z024.datum675.root Elkies28.K28Z024.datum676.root
    72091 72092 72093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum674 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum674 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum674 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum675 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum675 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum675 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum676 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum676 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum676 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145685) =
      [(72091, 2), (72092, 2), (72093, 2)])

/-- Fully split scalar CSR row 145686, above 912337. -/
theorem row_145686 : ordinaryPi (FullData.A.row (145686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912337) := ⟨Elkies28.K28Z024.datum678.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145686 : Fin 149155) 912337
    Elkies28.K28Z024.datum678.translatedRoot Elkies28.K28Z024.datum679.translatedRoot Elkies28.K28Z024.datum680.translatedRoot
    Elkies28.K28Z024.datum678.exponent Elkies28.K28Z024.datum679.exponent Elkies28.K28Z024.datum680.exponent
    Elkies28.K28Z024.datum678.root Elkies28.K28Z024.datum679.root Elkies28.K28Z024.datum680.root
    72095 72096 72097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum678 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum678 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum678 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum679 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum679 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum679 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum680 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum680 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum680 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145686) =
      [(72095, 2), (72096, 2), (72097, 2)])

/-- Fully split scalar CSR row 145687, above 912391. -/
theorem row_145687 : ordinaryPi (FullData.A.row (145687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912391) := ⟨Elkies28.K28Z024.datum682.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145687 : Fin 149155) 912391
    Elkies28.K28Z024.datum682.translatedRoot Elkies28.K28Z024.datum683.translatedRoot Elkies28.K28Z024.datum684.translatedRoot
    Elkies28.K28Z024.datum682.exponent Elkies28.K28Z024.datum683.exponent Elkies28.K28Z024.datum684.exponent
    Elkies28.K28Z024.datum682.root Elkies28.K28Z024.datum683.root Elkies28.K28Z024.datum684.root
    72099 72100 72101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum682 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum682 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum682 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum683 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum683 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum683 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum684 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum684 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum684 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145687) =
      [(72099, 2), (72100, 2), (72101, 2)])

/-- Fully split scalar CSR row 145688, above 912451. -/
theorem row_145688 : ordinaryPi (FullData.A.row (145688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912451) := ⟨Elkies28.K28Z024.datum687.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145688 : Fin 149155) 912451
    Elkies28.K28Z024.datum687.translatedRoot Elkies28.K28Z024.datum688.translatedRoot Elkies28.K28Z024.datum689.translatedRoot
    Elkies28.K28Z024.datum687.exponent Elkies28.K28Z024.datum688.exponent Elkies28.K28Z024.datum689.exponent
    Elkies28.K28Z024.datum687.root Elkies28.K28Z024.datum688.root Elkies28.K28Z024.datum689.root
    72104 72105 72106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum687 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum687 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum687 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum688 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum688 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum688 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum689 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum689 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum689 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145688) =
      [(72104, 2), (72105, 2), (72106, 2)])

/-- Fully split scalar CSR row 145689, above 912497. -/
theorem row_145689 : ordinaryPi (FullData.A.row (145689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912497) := ⟨Elkies28.K28Z024.datum693.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145689 : Fin 149155) 912497
    Elkies28.K28Z024.datum693.translatedRoot Elkies28.K28Z024.datum694.translatedRoot Elkies28.K28Z024.datum695.translatedRoot
    Elkies28.K28Z024.datum693.exponent Elkies28.K28Z024.datum694.exponent Elkies28.K28Z024.datum695.exponent
    Elkies28.K28Z024.datum693.root Elkies28.K28Z024.datum694.root Elkies28.K28Z024.datum695.root
    72110 72111 72112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum693 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum693 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum693 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum694 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum694 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum694 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum695 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum695 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum695 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145689) =
      [(72110, 2), (72111, 2), (72112, 2)])

/-- Fully split scalar CSR row 145690, above 912511. -/
theorem row_145690 : ordinaryPi (FullData.A.row (145690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912511) := ⟨Elkies28.K28Z024.datum696.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145690 : Fin 149155) 912511
    Elkies28.K28Z024.datum696.translatedRoot Elkies28.K28Z024.datum697.translatedRoot Elkies28.K28Z024.datum698.translatedRoot
    Elkies28.K28Z024.datum696.exponent Elkies28.K28Z024.datum697.exponent Elkies28.K28Z024.datum698.exponent
    Elkies28.K28Z024.datum696.root Elkies28.K28Z024.datum697.root Elkies28.K28Z024.datum698.root
    72113 72114 72115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum696 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum696 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum696 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum697 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum697 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum697 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum698 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum698 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum698 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145690) =
      [(72113, 2), (72114, 2), (72115, 2)])

/-- Fully split scalar CSR row 145691, above 912853. -/
theorem row_145691 : ordinaryPi (FullData.A.row (145691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912853) := ⟨Elkies28.K28Z024.datum708.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145691 : Fin 149155) 912853
    Elkies28.K28Z024.datum708.translatedRoot Elkies28.K28Z024.datum709.translatedRoot Elkies28.K28Z024.datum710.translatedRoot
    Elkies28.K28Z024.datum708.exponent Elkies28.K28Z024.datum709.exponent Elkies28.K28Z024.datum710.exponent
    Elkies28.K28Z024.datum708.root Elkies28.K28Z024.datum709.root Elkies28.K28Z024.datum710.root
    72125 72126 72127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum708 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum708 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum708 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum709 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum709 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum709 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum710 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum710 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum710 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145691) =
      [(72125, 2), (72126, 2), (72127, 2)])

/-- Fully split scalar CSR row 145692, above 912911. -/
theorem row_145692 : ordinaryPi (FullData.A.row (145692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912911) := ⟨Elkies28.K28Z024.datum712.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145692 : Fin 149155) 912911
    Elkies28.K28Z024.datum712.translatedRoot Elkies28.K28Z024.datum713.translatedRoot Elkies28.K28Z024.datum714.translatedRoot
    Elkies28.K28Z024.datum712.exponent Elkies28.K28Z024.datum713.exponent Elkies28.K28Z024.datum714.exponent
    Elkies28.K28Z024.datum712.root Elkies28.K28Z024.datum713.root Elkies28.K28Z024.datum714.root
    72129 72130 72131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum712 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum712 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum712 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum713 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum713 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum713 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum714 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum714 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum714 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145692) =
      [(72129, 2), (72130, 2), (72131, 2)])

/-- Fully split scalar CSR row 145693, above 912973. -/
theorem row_145693 : ordinaryPi (FullData.A.row (145693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912973) := ⟨Elkies28.K28Z024.datum720.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145693 : Fin 149155) 912973
    Elkies28.K28Z024.datum720.translatedRoot Elkies28.K28Z024.datum721.translatedRoot Elkies28.K28Z024.datum722.translatedRoot
    Elkies28.K28Z024.datum720.exponent Elkies28.K28Z024.datum721.exponent Elkies28.K28Z024.datum722.exponent
    Elkies28.K28Z024.datum720.root Elkies28.K28Z024.datum721.root Elkies28.K28Z024.datum722.root
    72137 72138 72139
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum720 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum720 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum720 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum721 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum721 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum721 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum722 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum722 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum722 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72139, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145693) =
      [(72137, 2), (72138, 2), (72139, 2)])

/-- Fully split scalar CSR row 145694, above 912979. -/
theorem row_145694 : ordinaryPi (FullData.A.row (145694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 912979) := ⟨Elkies28.K28Z024.datum723.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145694 : Fin 149155) 912979
    Elkies28.K28Z024.datum723.translatedRoot Elkies28.K28Z024.datum724.translatedRoot Elkies28.K28Z024.datum725.translatedRoot
    Elkies28.K28Z024.datum723.exponent Elkies28.K28Z024.datum724.exponent Elkies28.K28Z024.datum725.exponent
    Elkies28.K28Z024.datum723.root Elkies28.K28Z024.datum724.root Elkies28.K28Z024.datum725.root
    72140 72141 72142
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum723 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum723 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum723 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum724 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum724 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum724 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum725 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum725 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum725 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72142, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145694) =
      [(72140, 2), (72141, 2), (72142, 2)])

/-- Fully split scalar CSR row 145695, above 913177. -/
theorem row_145695 : ordinaryPi (FullData.A.row (145695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 913177) := ⟨Elkies28.K28Z024.datum733.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145695 : Fin 149155) 913177
    Elkies28.K28Z024.datum733.translatedRoot Elkies28.K28Z024.datum734.translatedRoot Elkies28.K28Z024.datum735.translatedRoot
    Elkies28.K28Z024.datum733.exponent Elkies28.K28Z024.datum734.exponent Elkies28.K28Z024.datum735.exponent
    Elkies28.K28Z024.datum733.root Elkies28.K28Z024.datum734.root Elkies28.K28Z024.datum735.root
    72150 72151 72152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum733 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum733 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum733 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum734 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum734 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum734 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum735 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum735 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum735 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145695) =
      [(72150, 2), (72151, 2), (72152, 2)])

/-- Fully split scalar CSR row 145696, above 913183. -/
theorem row_145696 : ordinaryPi (FullData.A.row (145696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 913183) := ⟨Elkies28.K28Z024.datum736.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145696 : Fin 149155) 913183
    Elkies28.K28Z024.datum736.translatedRoot Elkies28.K28Z024.datum737.translatedRoot Elkies28.K28Z024.datum738.translatedRoot
    Elkies28.K28Z024.datum736.exponent Elkies28.K28Z024.datum737.exponent Elkies28.K28Z024.datum738.exponent
    Elkies28.K28Z024.datum736.root Elkies28.K28Z024.datum737.root Elkies28.K28Z024.datum738.root
    72153 72154 72155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum736 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum736 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum736 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum737 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum737 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum737 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum738 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum738 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum738 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145696) =
      [(72153, 2), (72154, 2), (72155, 2)])

/-- Fully split scalar CSR row 145697, above 913417. -/
theorem row_145697 : ordinaryPi (FullData.A.row (145697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 913417) := ⟨Elkies28.K28Z024.datum745.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145697 : Fin 149155) 913417
    Elkies28.K28Z024.datum745.translatedRoot Elkies28.K28Z024.datum746.translatedRoot Elkies28.K28Z024.datum747.translatedRoot
    Elkies28.K28Z024.datum745.exponent Elkies28.K28Z024.datum746.exponent Elkies28.K28Z024.datum747.exponent
    Elkies28.K28Z024.datum745.root Elkies28.K28Z024.datum746.root Elkies28.K28Z024.datum747.root
    72162 72163 72164
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum745 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum745 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum745 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum746 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum746 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum746 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum747 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum747 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum747 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72164, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145697) =
      [(72162, 2), (72163, 2), (72164, 2)])

/-- Fully split scalar CSR row 145698, above 913573. -/
theorem row_145698 : ordinaryPi (FullData.A.row (145698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 913573) := ⟨Elkies28.K28Z024.datum756.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145698 : Fin 149155) 913573
    Elkies28.K28Z024.datum756.translatedRoot Elkies28.K28Z024.datum757.translatedRoot Elkies28.K28Z024.datum758.translatedRoot
    Elkies28.K28Z024.datum756.exponent Elkies28.K28Z024.datum757.exponent Elkies28.K28Z024.datum758.exponent
    Elkies28.K28Z024.datum756.root Elkies28.K28Z024.datum757.root Elkies28.K28Z024.datum758.root
    72173 72174 72175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum756 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum756 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum756 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum757 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum757 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum757 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum758 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum758 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum758 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145698) =
      [(72173, 2), (72174, 2), (72175, 2)])

/-- Fully split scalar CSR row 145699, above 913723. -/
theorem row_145699 : ordinaryPi (FullData.A.row (145699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 913723) := ⟨Elkies28.K28Z024.datum764.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145699 : Fin 149155) 913723
    Elkies28.K28Z024.datum764.translatedRoot Elkies28.K28Z024.datum765.translatedRoot Elkies28.K28Z024.datum766.translatedRoot
    Elkies28.K28Z024.datum764.exponent Elkies28.K28Z024.datum765.exponent Elkies28.K28Z024.datum766.exponent
    Elkies28.K28Z024.datum764.root Elkies28.K28Z024.datum765.root Elkies28.K28Z024.datum766.root
    72181 72182 72183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum764 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum764 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum764 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum765 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum765 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum765 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum766 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum766 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum766 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145699) =
      [(72181, 2), (72182, 2), (72183, 2)])

/-- Fully split scalar CSR row 145700, above 913739. -/
theorem row_145700 : ordinaryPi (FullData.A.row (145700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 913739) := ⟨Elkies28.K28Z024.datum767.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145700 : Fin 149155) 913739
    Elkies28.K28Z024.datum767.translatedRoot Elkies28.K28Z024.datum768.translatedRoot Elkies28.K28Z024.datum769.translatedRoot
    Elkies28.K28Z024.datum767.exponent Elkies28.K28Z024.datum768.exponent Elkies28.K28Z024.datum769.exponent
    Elkies28.K28Z024.datum767.root Elkies28.K28Z024.datum768.root Elkies28.K28Z024.datum769.root
    72184 72185 72186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum767 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum767 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum767 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum768 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum768 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum768 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum769 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum769 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum769 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145700) =
      [(72184, 2), (72185, 2), (72186, 2)])

/-- Fully split scalar CSR row 145701, above 913811. -/
theorem row_145701 : ordinaryPi (FullData.A.row (145701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 913811) := ⟨Elkies28.K28Z024.datum772.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145701 : Fin 149155) 913811
    Elkies28.K28Z024.datum772.translatedRoot Elkies28.K28Z024.datum773.translatedRoot Elkies28.K28Z024.datum774.translatedRoot
    Elkies28.K28Z024.datum772.exponent Elkies28.K28Z024.datum773.exponent Elkies28.K28Z024.datum774.exponent
    Elkies28.K28Z024.datum772.root Elkies28.K28Z024.datum773.root Elkies28.K28Z024.datum774.root
    72189 72190 72191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum772 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum772 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum772 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum773 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum773 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum773 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum774 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum774 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum774 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145701) =
      [(72189, 2), (72190, 2), (72191, 2)])

/-- Fully split scalar CSR row 145702, above 914021. -/
theorem row_145702 : ordinaryPi (FullData.A.row (145702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 914021) := ⟨Elkies28.K28Z024.datum782.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145702 : Fin 149155) 914021
    Elkies28.K28Z024.datum782.translatedRoot Elkies28.K28Z024.datum783.translatedRoot Elkies28.K28Z024.datum784.translatedRoot
    Elkies28.K28Z024.datum782.exponent Elkies28.K28Z024.datum783.exponent Elkies28.K28Z024.datum784.exponent
    Elkies28.K28Z024.datum782.root Elkies28.K28Z024.datum783.root Elkies28.K28Z024.datum784.root
    72199 72200 72201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum782 ∈ Elkies28.K28C360.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum782 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum782 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum783 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum783 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum783 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum784 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum784 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum784 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145702) =
      [(72199, 2), (72200, 2), (72201, 2)])

/-- Fully split scalar CSR row 145703, above 914027. -/
theorem row_145703 : ordinaryPi (FullData.A.row (145703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 914027) := ⟨Elkies28.K28Z024.datum785.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145703 : Fin 149155) 914027
    Elkies28.K28Z024.datum785.translatedRoot Elkies28.K28Z024.datum786.translatedRoot Elkies28.K28Z024.datum787.translatedRoot
    Elkies28.K28Z024.datum785.exponent Elkies28.K28Z024.datum786.exponent Elkies28.K28Z024.datum787.exponent
    Elkies28.K28Z024.datum785.root Elkies28.K28Z024.datum786.root Elkies28.K28Z024.datum787.root
    72202 72203 72204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum785 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum785 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum785 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum786 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum786 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum786 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum787 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum787 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum787 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145703) =
      [(72202, 2), (72203, 2), (72204, 2)])

/-- Fully split scalar CSR row 145704, above 914117. -/
theorem row_145704 : ordinaryPi (FullData.A.row (145704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 914117) := ⟨Elkies28.K28Z024.datum788.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145704 : Fin 149155) 914117
    Elkies28.K28Z024.datum788.translatedRoot Elkies28.K28Z024.datum789.translatedRoot Elkies28.K28Z024.datum790.translatedRoot
    Elkies28.K28Z024.datum788.exponent Elkies28.K28Z024.datum789.exponent Elkies28.K28Z024.datum790.exponent
    Elkies28.K28Z024.datum788.root Elkies28.K28Z024.datum789.root Elkies28.K28Z024.datum790.root
    72205 72206 72207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum788 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum788 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum788 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum789 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum789 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum789 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum790 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum790 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum790 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145704) =
      [(72205, 2), (72206, 2), (72207, 2)])

/-- Fully split scalar CSR row 145705, above 914131. -/
theorem row_145705 : ordinaryPi (FullData.A.row (145705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 914131) := ⟨Elkies28.K28Z024.datum791.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145705 : Fin 149155) 914131
    Elkies28.K28Z024.datum791.translatedRoot Elkies28.K28Z024.datum792.translatedRoot Elkies28.K28Z024.datum793.translatedRoot
    Elkies28.K28Z024.datum791.exponent Elkies28.K28Z024.datum792.exponent Elkies28.K28Z024.datum793.exponent
    Elkies28.K28Z024.datum791.root Elkies28.K28Z024.datum792.root Elkies28.K28Z024.datum793.root
    72208 72209 72210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum791 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum791 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum791 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum792 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum792 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum792 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum793 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum793 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum793 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145705) =
      [(72208, 2), (72209, 2), (72210, 2)])

/-- Fully split scalar CSR row 145706, above 914219. -/
theorem row_145706 : ordinaryPi (FullData.A.row (145706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 914219) := ⟨Elkies28.K28Z024.datum797.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145706 : Fin 149155) 914219
    Elkies28.K28Z024.datum797.translatedRoot Elkies28.K28Z024.datum798.translatedRoot Elkies28.K28Z024.datum799.translatedRoot
    Elkies28.K28Z024.datum797.exponent Elkies28.K28Z024.datum798.exponent Elkies28.K28Z024.datum799.exponent
    Elkies28.K28Z024.datum797.root Elkies28.K28Z024.datum798.root Elkies28.K28Z024.datum799.root
    72214 72215 72216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum797 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum797 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum797 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum798 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum798 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum798 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum799 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum799 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum799 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145706) =
      [(72214, 2), (72215, 2), (72216, 2)])

/-- Fully split scalar CSR row 145707, above 914429. -/
theorem row_145707 : ordinaryPi (FullData.A.row (145707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 914429) := ⟨Elkies28.K28Z024.datum812.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145707 : Fin 149155) 914429
    Elkies28.K28Z024.datum812.translatedRoot Elkies28.K28Z024.datum813.translatedRoot Elkies28.K28Z024.datum814.translatedRoot
    Elkies28.K28Z024.datum812.exponent Elkies28.K28Z024.datum813.exponent Elkies28.K28Z024.datum814.exponent
    Elkies28.K28Z024.datum812.root Elkies28.K28Z024.datum813.root Elkies28.K28Z024.datum814.root
    72229 72230 72231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum812 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum812 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum812 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum813 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum813 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum813 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum814 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum814 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum814 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145707) =
      [(72229, 2), (72230, 2), (72231, 2)])

/-- Fully split scalar CSR row 145708, above 914713. -/
theorem row_145708 : ordinaryPi (FullData.A.row (145708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 914713) := ⟨Elkies28.K28Z024.datum826.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145708 : Fin 149155) 914713
    Elkies28.K28Z024.datum826.translatedRoot Elkies28.K28Z024.datum827.translatedRoot Elkies28.K28Z024.datum828.translatedRoot
    Elkies28.K28Z024.datum826.exponent Elkies28.K28Z024.datum827.exponent Elkies28.K28Z024.datum828.exponent
    Elkies28.K28Z024.datum826.root Elkies28.K28Z024.datum827.root Elkies28.K28Z024.datum828.root
    72243 72244 72245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum826 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum826 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum826 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum827 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum827 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum827 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum828 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum828 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum828 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145708) =
      [(72243, 2), (72244, 2), (72245, 2)])

/-- Fully split scalar CSR row 145709, above 914777. -/
theorem row_145709 : ordinaryPi (FullData.A.row (145709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 914777) := ⟨Elkies28.K28Z024.datum830.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145709 : Fin 149155) 914777
    Elkies28.K28Z024.datum830.translatedRoot Elkies28.K28Z024.datum831.translatedRoot Elkies28.K28Z024.datum832.translatedRoot
    Elkies28.K28Z024.datum830.exponent Elkies28.K28Z024.datum831.exponent Elkies28.K28Z024.datum832.exponent
    Elkies28.K28Z024.datum830.root Elkies28.K28Z024.datum831.root Elkies28.K28Z024.datum832.root
    72247 72248 72249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum830 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum830 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum830 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum831 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum831 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum831 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum832 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum832 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum832 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145709) =
      [(72247, 2), (72248, 2), (72249, 2)])

/-- Fully split scalar CSR row 145710, above 914813. -/
theorem row_145710 : ordinaryPi (FullData.A.row (145710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 914813) := ⟨Elkies28.K28Z024.datum836.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145710 : Fin 149155) 914813
    Elkies28.K28Z024.datum836.translatedRoot Elkies28.K28Z024.datum837.translatedRoot Elkies28.K28Z024.datum838.translatedRoot
    Elkies28.K28Z024.datum836.exponent Elkies28.K28Z024.datum837.exponent Elkies28.K28Z024.datum838.exponent
    Elkies28.K28Z024.datum836.root Elkies28.K28Z024.datum837.root Elkies28.K28Z024.datum838.root
    72253 72254 72255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum836 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum836 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum836 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum837 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum837 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum837 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum838 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum838 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum838 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145710) =
      [(72253, 2), (72254, 2), (72255, 2)])

/-- Fully split scalar CSR row 145711, above 914857. -/
theorem row_145711 : ordinaryPi (FullData.A.row (145711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 914857) := ⟨Elkies28.K28Z024.datum841.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145711 : Fin 149155) 914857
    Elkies28.K28Z024.datum841.translatedRoot Elkies28.K28Z024.datum842.translatedRoot Elkies28.K28Z024.datum843.translatedRoot
    Elkies28.K28Z024.datum841.exponent Elkies28.K28Z024.datum842.exponent Elkies28.K28Z024.datum843.exponent
    Elkies28.K28Z024.datum841.root Elkies28.K28Z024.datum842.root Elkies28.K28Z024.datum843.root
    72258 72259 72260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum841 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum841 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum841 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum842 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum842 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum842 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum843 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum843 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum843 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145711) =
      [(72258, 2), (72259, 2), (72260, 2)])

/-- Fully split scalar CSR row 145712, above 915259. -/
theorem row_145712 : ordinaryPi (FullData.A.row (145712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915259) := ⟨Elkies28.K28Z024.datum867.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145712 : Fin 149155) 915259
    Elkies28.K28Z024.datum867.translatedRoot Elkies28.K28Z024.datum868.translatedRoot Elkies28.K28Z024.datum869.translatedRoot
    Elkies28.K28Z024.datum867.exponent Elkies28.K28Z024.datum868.exponent Elkies28.K28Z024.datum869.exponent
    Elkies28.K28Z024.datum867.root Elkies28.K28Z024.datum868.root Elkies28.K28Z024.datum869.root
    72284 72285 72286
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum867 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum867 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum867 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum868 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum868 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum868 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum869 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum869 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum869 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72286, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145712) =
      [(72284, 2), (72285, 2), (72286, 2)])

/-- Fully split scalar CSR row 145713, above 915301. -/
theorem row_145713 : ordinaryPi (FullData.A.row (145713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915301) := ⟨Elkies28.K28Z024.datum870.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145713 : Fin 149155) 915301
    Elkies28.K28Z024.datum870.translatedRoot Elkies28.K28Z024.datum871.translatedRoot Elkies28.K28Z024.datum872.translatedRoot
    Elkies28.K28Z024.datum870.exponent Elkies28.K28Z024.datum871.exponent Elkies28.K28Z024.datum872.exponent
    Elkies28.K28Z024.datum870.root Elkies28.K28Z024.datum871.root Elkies28.K28Z024.datum872.root
    72287 72288 72289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum870 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum870 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum870 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum871 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum871 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum871 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum872 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum872 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum872 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145713) =
      [(72287, 2), (72288, 2), (72289, 2)])

/-- Fully split scalar CSR row 145714, above 915379. -/
theorem row_145714 : ordinaryPi (FullData.A.row (145714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915379) := ⟨Elkies28.K28Z024.datum876.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145714 : Fin 149155) 915379
    Elkies28.K28Z024.datum876.translatedRoot Elkies28.K28Z024.datum877.translatedRoot Elkies28.K28Z024.datum878.translatedRoot
    Elkies28.K28Z024.datum876.exponent Elkies28.K28Z024.datum877.exponent Elkies28.K28Z024.datum878.exponent
    Elkies28.K28Z024.datum876.root Elkies28.K28Z024.datum877.root Elkies28.K28Z024.datum878.root
    72293 72294 72295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum876 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum876 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum876 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum877 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum877 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum877 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum878 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum878 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum878 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145714) =
      [(72293, 2), (72294, 2), (72295, 2)])

/-- Fully split scalar CSR row 145715, above 915437. -/
theorem row_145715 : ordinaryPi (FullData.A.row (145715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915437) := ⟨Elkies28.K28Z024.datum879.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145715 : Fin 149155) 915437
    Elkies28.K28Z024.datum879.translatedRoot Elkies28.K28Z024.datum880.translatedRoot Elkies28.K28Z024.datum881.translatedRoot
    Elkies28.K28Z024.datum879.exponent Elkies28.K28Z024.datum880.exponent Elkies28.K28Z024.datum881.exponent
    Elkies28.K28Z024.datum879.root Elkies28.K28Z024.datum880.root Elkies28.K28Z024.datum881.root
    72296 72297 72298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum879 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum879 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum879 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum880 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum880 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum880 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum881 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum881 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum881 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145715) =
      [(72296, 2), (72297, 2), (72298, 2)])

/-- Fully split scalar CSR row 145716, above 915487. -/
theorem row_145716 : ordinaryPi (FullData.A.row (145716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915487) := ⟨Elkies28.K28Z024.datum884.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145716 : Fin 149155) 915487
    Elkies28.K28Z024.datum884.translatedRoot Elkies28.K28Z024.datum885.translatedRoot Elkies28.K28Z024.datum886.translatedRoot
    Elkies28.K28Z024.datum884.exponent Elkies28.K28Z024.datum885.exponent Elkies28.K28Z024.datum886.exponent
    Elkies28.K28Z024.datum884.root Elkies28.K28Z024.datum885.root Elkies28.K28Z024.datum886.root
    72301 72302 72303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum884 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum884 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum884 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum885 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum885 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum885 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum886 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum886 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum886 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145716) =
      [(72301, 2), (72302, 2), (72303, 2)])

/-- Fully split scalar CSR row 145717, above 915527. -/
theorem row_145717 : ordinaryPi (FullData.A.row (145717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915527) := ⟨Elkies28.K28Z024.datum887.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145717 : Fin 149155) 915527
    Elkies28.K28Z024.datum887.translatedRoot Elkies28.K28Z024.datum888.translatedRoot Elkies28.K28Z024.datum889.translatedRoot
    Elkies28.K28Z024.datum887.exponent Elkies28.K28Z024.datum888.exponent Elkies28.K28Z024.datum889.exponent
    Elkies28.K28Z024.datum887.root Elkies28.K28Z024.datum888.root Elkies28.K28Z024.datum889.root
    72304 72305 72306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum887 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum887 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum887 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum888 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum888 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum888 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum889 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum889 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum889 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145717) =
      [(72304, 2), (72305, 2), (72306, 2)])

/-- Fully split scalar CSR row 145718, above 915587. -/
theorem row_145718 : ordinaryPi (FullData.A.row (145718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915587) := ⟨Elkies28.K28Z024.datum893.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145718 : Fin 149155) 915587
    Elkies28.K28Z024.datum893.translatedRoot Elkies28.K28Z024.datum894.translatedRoot Elkies28.K28Z024.datum895.translatedRoot
    Elkies28.K28Z024.datum893.exponent Elkies28.K28Z024.datum894.exponent Elkies28.K28Z024.datum895.exponent
    Elkies28.K28Z024.datum893.root Elkies28.K28Z024.datum894.root Elkies28.K28Z024.datum895.root
    72310 72311 72312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum893 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum893 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum893 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum894 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum894 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum894 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum895 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum895 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum895 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145718) =
      [(72310, 2), (72311, 2), (72312, 2)])

/-- Fully split scalar CSR row 145719, above 915697. -/
theorem row_145719 : ordinaryPi (FullData.A.row (145719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915697) := ⟨Elkies28.K28Z024.datum901.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145719 : Fin 149155) 915697
    Elkies28.K28Z024.datum901.translatedRoot Elkies28.K28Z024.datum902.translatedRoot Elkies28.K28Z024.datum903.translatedRoot
    Elkies28.K28Z024.datum901.exponent Elkies28.K28Z024.datum902.exponent Elkies28.K28Z024.datum903.exponent
    Elkies28.K28Z024.datum901.root Elkies28.K28Z024.datum902.root Elkies28.K28Z024.datum903.root
    72318 72319 72320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum901 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum901 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum901 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum902 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum902 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum902 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum903 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum903 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum903 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145719) =
      [(72318, 2), (72319, 2), (72320, 2)])

/-- Fully split scalar CSR row 145720, above 915763. -/
theorem row_145720 : ordinaryPi (FullData.A.row (145720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915763) := ⟨Elkies28.K28Z024.datum908.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145720 : Fin 149155) 915763
    Elkies28.K28Z024.datum908.translatedRoot Elkies28.K28Z024.datum909.translatedRoot Elkies28.K28Z024.datum910.translatedRoot
    Elkies28.K28Z024.datum908.exponent Elkies28.K28Z024.datum909.exponent Elkies28.K28Z024.datum910.exponent
    Elkies28.K28Z024.datum908.root Elkies28.K28Z024.datum909.root Elkies28.K28Z024.datum910.root
    72325 72326 72327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum908 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum908 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum908 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum909 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum909 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum909 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum910 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum910 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum910 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145720) =
      [(72325, 2), (72326, 2), (72327, 2)])

/-- Fully split scalar CSR row 145721, above 915799. -/
theorem row_145721 : ordinaryPi (FullData.A.row (145721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915799) := ⟨Elkies28.K28Z024.datum912.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145721 : Fin 149155) 915799
    Elkies28.K28Z024.datum912.translatedRoot Elkies28.K28Z024.datum913.translatedRoot Elkies28.K28Z024.datum914.translatedRoot
    Elkies28.K28Z024.datum912.exponent Elkies28.K28Z024.datum913.exponent Elkies28.K28Z024.datum914.exponent
    Elkies28.K28Z024.datum912.root Elkies28.K28Z024.datum913.root Elkies28.K28Z024.datum914.root
    72329 72330 72331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum912 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum912 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum912 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum913 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum913 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum913 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum914 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum914 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum914 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145721) =
      [(72329, 2), (72330, 2), (72331, 2)])

/-- Fully split scalar CSR row 145722, above 915839. -/
theorem row_145722 : ordinaryPi (FullData.A.row (145722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915839) := ⟨Elkies28.K28Z024.datum915.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145722 : Fin 149155) 915839
    Elkies28.K28Z024.datum915.translatedRoot Elkies28.K28Z024.datum916.translatedRoot Elkies28.K28Z024.datum917.translatedRoot
    Elkies28.K28Z024.datum915.exponent Elkies28.K28Z024.datum916.exponent Elkies28.K28Z024.datum917.exponent
    Elkies28.K28Z024.datum915.root Elkies28.K28Z024.datum916.root Elkies28.K28Z024.datum917.root
    72332 72333 72334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum915 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum915 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum915 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum916 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum916 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum916 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum917 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum917 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum917 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145722) =
      [(72332, 2), (72333, 2), (72334, 2)])

/-- Fully split scalar CSR row 145723, above 915881. -/
theorem row_145723 : ordinaryPi (FullData.A.row (145723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915881) := ⟨Elkies28.K28Z024.datum920.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145723 : Fin 149155) 915881
    Elkies28.K28Z024.datum920.translatedRoot Elkies28.K28Z024.datum921.translatedRoot Elkies28.K28Z024.datum922.translatedRoot
    Elkies28.K28Z024.datum920.exponent Elkies28.K28Z024.datum921.exponent Elkies28.K28Z024.datum922.exponent
    Elkies28.K28Z024.datum920.root Elkies28.K28Z024.datum921.root Elkies28.K28Z024.datum922.root
    72337 72338 72339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum920 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum920 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum920 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum921 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum921 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum921 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum922 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum922 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum922 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145723) =
      [(72337, 2), (72338, 2), (72339, 2)])

/-- Fully split scalar CSR row 145724, above 915917. -/
theorem row_145724 : ordinaryPi (FullData.A.row (145724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915917) := ⟨Elkies28.K28Z024.datum923.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145724 : Fin 149155) 915917
    Elkies28.K28Z024.datum923.translatedRoot Elkies28.K28Z024.datum924.translatedRoot Elkies28.K28Z024.datum925.translatedRoot
    Elkies28.K28Z024.datum923.exponent Elkies28.K28Z024.datum924.exponent Elkies28.K28Z024.datum925.exponent
    Elkies28.K28Z024.datum923.root Elkies28.K28Z024.datum924.root Elkies28.K28Z024.datum925.root
    72340 72341 72342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum923 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum923 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum923 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum924 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum924 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum924 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum925 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum925 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum925 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145724) =
      [(72340, 2), (72341, 2), (72342, 2)])

/-- Fully split scalar CSR row 145725, above 915949. -/
theorem row_145725 : ordinaryPi (FullData.A.row (145725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915949) := ⟨Elkies28.K28Z024.datum927.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145725 : Fin 149155) 915949
    Elkies28.K28Z024.datum927.translatedRoot Elkies28.K28Z024.datum928.translatedRoot Elkies28.K28Z024.datum929.translatedRoot
    Elkies28.K28Z024.datum927.exponent Elkies28.K28Z024.datum928.exponent Elkies28.K28Z024.datum929.exponent
    Elkies28.K28Z024.datum927.root Elkies28.K28Z024.datum928.root Elkies28.K28Z024.datum929.root
    72344 72345 72346
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum927 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum927 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum927 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum928 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum928 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum928 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum929 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum929 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum929 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72346, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145725) =
      [(72344, 2), (72345, 2), (72346, 2)])

/-- Fully split scalar CSR row 145726, above 915961. -/
theorem row_145726 : ordinaryPi (FullData.A.row (145726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 915961) := ⟨Elkies28.K28Z024.datum930.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145726 : Fin 149155) 915961
    Elkies28.K28Z024.datum930.translatedRoot Elkies28.K28Z024.datum931.translatedRoot Elkies28.K28Z024.datum932.translatedRoot
    Elkies28.K28Z024.datum930.exponent Elkies28.K28Z024.datum931.exponent Elkies28.K28Z024.datum932.exponent
    Elkies28.K28Z024.datum930.root Elkies28.K28Z024.datum931.root Elkies28.K28Z024.datum932.root
    72347 72348 72349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum930 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum930 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum930 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum931 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum931 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum931 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum932 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum932 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum932 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145726) =
      [(72347, 2), (72348, 2), (72349, 2)])

/-- Fully split scalar CSR row 145727, above 916103. -/
theorem row_145727 : ordinaryPi (FullData.A.row (145727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916103) := ⟨Elkies28.K28Z024.datum938.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145727 : Fin 149155) 916103
    Elkies28.K28Z024.datum938.translatedRoot Elkies28.K28Z024.datum939.translatedRoot Elkies28.K28Z024.datum940.translatedRoot
    Elkies28.K28Z024.datum938.exponent Elkies28.K28Z024.datum939.exponent Elkies28.K28Z024.datum940.exponent
    Elkies28.K28Z024.datum938.root Elkies28.K28Z024.datum939.root Elkies28.K28Z024.datum940.root
    72355 72356 72357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum938 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum938 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum938 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum939 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum939 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum939 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum940 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum940 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum940 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145727) =
      [(72355, 2), (72356, 2), (72357, 2)])

/-- Fully split scalar CSR row 145728, above 916121. -/
theorem row_145728 : ordinaryPi (FullData.A.row (145728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916121) := ⟨Elkies28.K28Z024.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145728 : Fin 149155) 916121
    Elkies28.K28Z024.datum941.translatedRoot Elkies28.K28Z024.datum942.translatedRoot Elkies28.K28Z024.datum943.translatedRoot
    Elkies28.K28Z024.datum941.exponent Elkies28.K28Z024.datum942.exponent Elkies28.K28Z024.datum943.exponent
    Elkies28.K28Z024.datum941.root Elkies28.K28Z024.datum942.root Elkies28.K28Z024.datum943.root
    72358 72359 72360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum941 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum941 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum941 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum942 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum942 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum942 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum943 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum943 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum943 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145728) =
      [(72358, 2), (72359, 2), (72360, 2)])

/-- Fully split scalar CSR row 145729, above 916129. -/
theorem row_145729 : ordinaryPi (FullData.A.row (145729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916129) := ⟨Elkies28.K28Z024.datum945.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145729 : Fin 149155) 916129
    Elkies28.K28Z024.datum945.translatedRoot Elkies28.K28Z024.datum946.translatedRoot Elkies28.K28Z024.datum947.translatedRoot
    Elkies28.K28Z024.datum945.exponent Elkies28.K28Z024.datum946.exponent Elkies28.K28Z024.datum947.exponent
    Elkies28.K28Z024.datum945.root Elkies28.K28Z024.datum946.root Elkies28.K28Z024.datum947.root
    72362 72363 72364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum945 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum945 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum945 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum946 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum946 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum946 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum947 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum947 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum947 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145729) =
      [(72362, 2), (72363, 2), (72364, 2)])

/-- Fully split scalar CSR row 145730, above 916183. -/
theorem row_145730 : ordinaryPi (FullData.A.row (145730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916183) := ⟨Elkies28.K28Z024.datum950.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145730 : Fin 149155) 916183
    Elkies28.K28Z024.datum950.translatedRoot Elkies28.K28Z024.datum951.translatedRoot Elkies28.K28Z024.datum952.translatedRoot
    Elkies28.K28Z024.datum950.exponent Elkies28.K28Z024.datum951.exponent Elkies28.K28Z024.datum952.exponent
    Elkies28.K28Z024.datum950.root Elkies28.K28Z024.datum951.root Elkies28.K28Z024.datum952.root
    72367 72368 72369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum950 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum950 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum950 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum951 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum951 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum951 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum952 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum952 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum952 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145730) =
      [(72367, 2), (72368, 2), (72369, 2)])

/-- Fully split scalar CSR row 145731, above 916189. -/
theorem row_145731 : ordinaryPi (FullData.A.row (145731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916189) := ⟨Elkies28.K28Z024.datum954.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145731 : Fin 149155) 916189
    Elkies28.K28Z024.datum954.translatedRoot Elkies28.K28Z024.datum955.translatedRoot Elkies28.K28Z024.datum956.translatedRoot
    Elkies28.K28Z024.datum954.exponent Elkies28.K28Z024.datum955.exponent Elkies28.K28Z024.datum956.exponent
    Elkies28.K28Z024.datum954.root Elkies28.K28Z024.datum955.root Elkies28.K28Z024.datum956.root
    72371 72372 72373
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum954 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum954 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum954 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum955 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum955 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum955 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum956 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum956 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum956 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72373, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145731) =
      [(72371, 2), (72372, 2), (72373, 2)])

/-- Fully split scalar CSR row 145732, above 916217. -/
theorem row_145732 : ordinaryPi (FullData.A.row (145732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916217) := ⟨Elkies28.K28Z024.datum958.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145732 : Fin 149155) 916217
    Elkies28.K28Z024.datum958.translatedRoot Elkies28.K28Z024.datum959.translatedRoot Elkies28.K28Z024.datum960.translatedRoot
    Elkies28.K28Z024.datum958.exponent Elkies28.K28Z024.datum959.exponent Elkies28.K28Z024.datum960.exponent
    Elkies28.K28Z024.datum958.root Elkies28.K28Z024.datum959.root Elkies28.K28Z024.datum960.root
    72375 72376 72377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum958 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum958 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum958 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum959 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum959 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum959 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum960 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum960 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum960 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145732) =
      [(72375, 2), (72376, 2), (72377, 2)])

/-- Fully split scalar CSR row 145733, above 916291. -/
theorem row_145733 : ordinaryPi (FullData.A.row (145733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916291) := ⟨Elkies28.K28Z024.datum962.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145733 : Fin 149155) 916291
    Elkies28.K28Z024.datum962.translatedRoot Elkies28.K28Z024.datum963.translatedRoot Elkies28.K28Z024.datum964.translatedRoot
    Elkies28.K28Z024.datum962.exponent Elkies28.K28Z024.datum963.exponent Elkies28.K28Z024.datum964.exponent
    Elkies28.K28Z024.datum962.root Elkies28.K28Z024.datum963.root Elkies28.K28Z024.datum964.root
    72379 72380 72381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum962 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum962 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum962 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum963 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum963 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum963 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum964 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum964 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum964 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145733) =
      [(72379, 2), (72380, 2), (72381, 2)])

/-- Fully split scalar CSR row 145734, above 916319. -/
theorem row_145734 : ordinaryPi (FullData.A.row (145734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916319) := ⟨Elkies28.K28Z024.datum965.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145734 : Fin 149155) 916319
    Elkies28.K28Z024.datum965.translatedRoot Elkies28.K28Z024.datum966.translatedRoot Elkies28.K28Z024.datum967.translatedRoot
    Elkies28.K28Z024.datum965.exponent Elkies28.K28Z024.datum966.exponent Elkies28.K28Z024.datum967.exponent
    Elkies28.K28Z024.datum965.root Elkies28.K28Z024.datum966.root Elkies28.K28Z024.datum967.root
    72382 72383 72384
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum965 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum965 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum965 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum966 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum966 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum966 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum967 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum967 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum967 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72384, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145734) =
      [(72382, 2), (72383, 2), (72384, 2)])

/-- Fully split scalar CSR row 145735, above 916477. -/
theorem row_145735 : ordinaryPi (FullData.A.row (145735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916477) := ⟨Elkies28.K28Z024.datum975.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145735 : Fin 149155) 916477
    Elkies28.K28Z024.datum975.translatedRoot Elkies28.K28Z024.datum976.translatedRoot Elkies28.K28Z024.datum977.translatedRoot
    Elkies28.K28Z024.datum975.exponent Elkies28.K28Z024.datum976.exponent Elkies28.K28Z024.datum977.exponent
    Elkies28.K28Z024.datum975.root Elkies28.K28Z024.datum976.root Elkies28.K28Z024.datum977.root
    72392 72393 72394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum975 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum975 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum975 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum976 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum976 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum976 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum977 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum977 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum977 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145735) =
      [(72392, 2), (72393, 2), (72394, 2)])

/-- Fully split scalar CSR row 145736, above 916507. -/
theorem row_145736 : ordinaryPi (FullData.A.row (145736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916507) := ⟨Elkies28.K28Z024.datum978.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145736 : Fin 149155) 916507
    Elkies28.K28Z024.datum978.translatedRoot Elkies28.K28Z024.datum979.translatedRoot Elkies28.K28Z024.datum980.translatedRoot
    Elkies28.K28Z024.datum978.exponent Elkies28.K28Z024.datum979.exponent Elkies28.K28Z024.datum980.exponent
    Elkies28.K28Z024.datum978.root Elkies28.K28Z024.datum979.root Elkies28.K28Z024.datum980.root
    72395 72396 72397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum978 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum978 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum978 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum979 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum979 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum979 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum980 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum980 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum980 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145736) =
      [(72395, 2), (72396, 2), (72397, 2)])

/-- Fully split scalar CSR row 145737, above 916561. -/
theorem row_145737 : ordinaryPi (FullData.A.row (145737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916561) := ⟨Elkies28.K28Z024.datum981.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145737 : Fin 149155) 916561
    Elkies28.K28Z024.datum981.translatedRoot Elkies28.K28Z024.datum982.translatedRoot Elkies28.K28Z024.datum983.translatedRoot
    Elkies28.K28Z024.datum981.exponent Elkies28.K28Z024.datum982.exponent Elkies28.K28Z024.datum983.exponent
    Elkies28.K28Z024.datum981.root Elkies28.K28Z024.datum982.root Elkies28.K28Z024.datum983.root
    72398 72399 72400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum981 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum981 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum981 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum982 ∈ Elkies28.K28C361.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum982 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum982 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum983 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum983 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum983 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145737) =
      [(72398, 2), (72399, 2), (72400, 2)])

/-- Fully split scalar CSR row 145738, above 916583. -/
theorem row_145738 : ordinaryPi (FullData.A.row (145738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916583) := ⟨Elkies28.K28Z024.datum985.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145738 : Fin 149155) 916583
    Elkies28.K28Z024.datum985.translatedRoot Elkies28.K28Z024.datum986.translatedRoot Elkies28.K28Z024.datum987.translatedRoot
    Elkies28.K28Z024.datum985.exponent Elkies28.K28Z024.datum986.exponent Elkies28.K28Z024.datum987.exponent
    Elkies28.K28Z024.datum985.root Elkies28.K28Z024.datum986.root Elkies28.K28Z024.datum987.root
    72402 72403 72404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum985 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum985 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum985 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum986 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum986 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum986 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum987 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum987 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum987 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145738) =
      [(72402, 2), (72403, 2), (72404, 2)])

/-- Fully split scalar CSR row 145739, above 916649. -/
theorem row_145739 : ordinaryPi (FullData.A.row (145739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916649) := ⟨Elkies28.K28Z024.datum990.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145739 : Fin 149155) 916649
    Elkies28.K28Z024.datum990.translatedRoot Elkies28.K28Z024.datum991.translatedRoot Elkies28.K28Z024.datum992.translatedRoot
    Elkies28.K28Z024.datum990.exponent Elkies28.K28Z024.datum991.exponent Elkies28.K28Z024.datum992.exponent
    Elkies28.K28Z024.datum990.root Elkies28.K28Z024.datum991.root Elkies28.K28Z024.datum992.root
    72407 72408 72409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum990 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum990 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum990 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum991 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum991 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum991 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum992 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum992 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum992 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145739) =
      [(72407, 2), (72408, 2), (72409, 2)])

/-- Fully split scalar CSR row 145740, above 916679. -/
theorem row_145740 : ordinaryPi (FullData.A.row (145740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916679) := ⟨Elkies28.K28Z024.datum994.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145740 : Fin 149155) 916679
    Elkies28.K28Z024.datum994.translatedRoot Elkies28.K28Z024.datum995.translatedRoot Elkies28.K28Z024.datum996.translatedRoot
    Elkies28.K28Z024.datum994.exponent Elkies28.K28Z024.datum995.exponent Elkies28.K28Z024.datum996.exponent
    Elkies28.K28Z024.datum994.root Elkies28.K28Z024.datum995.root Elkies28.K28Z024.datum996.root
    72411 72412 72413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum994 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum994 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum994 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum995 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum995 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum995 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum996 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum996 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum996 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145740) =
      [(72411, 2), (72412, 2), (72413, 2)])

/-- Fully split scalar CSR row 145741, above 916781. -/
theorem row_145741 : ordinaryPi (FullData.A.row (145741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916781) := ⟨Elkies28.K28Z024.datum998.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145741 : Fin 149155) 916781
    Elkies28.K28Z024.datum998.translatedRoot Elkies28.K28Z024.datum999.translatedRoot Elkies28.K28Z025.datum000.translatedRoot
    Elkies28.K28Z024.datum998.exponent Elkies28.K28Z024.datum999.exponent Elkies28.K28Z025.datum000.exponent
    Elkies28.K28Z024.datum998.root Elkies28.K28Z024.datum999.root Elkies28.K28Z025.datum000.root
    72415 72416 72417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum998 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum998 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum998 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum999 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum999 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum999 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z024.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum000 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum000 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum000 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145741) =
      [(72415, 2), (72416, 2), (72417, 2)])

/-- Fully split scalar CSR row 145742, above 916931. -/
theorem row_145742 : ordinaryPi (FullData.A.row (145742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916931) := ⟨Elkies28.K28Z025.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145742 : Fin 149155) 916931
    Elkies28.K28Z025.datum004.translatedRoot Elkies28.K28Z025.datum005.translatedRoot Elkies28.K28Z025.datum006.translatedRoot
    Elkies28.K28Z025.datum004.exponent Elkies28.K28Z025.datum005.exponent Elkies28.K28Z025.datum006.exponent
    Elkies28.K28Z025.datum004.root Elkies28.K28Z025.datum005.root Elkies28.K28Z025.datum006.root
    72421 72422 72423
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum004 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum004 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum004 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum005 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum005 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum005 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum006 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum006 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum006 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72423, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145742) =
      [(72421, 2), (72422, 2), (72423, 2)])

/-- Fully split scalar CSR row 145743, above 916939. -/
theorem row_145743 : ordinaryPi (FullData.A.row (145743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916939) := ⟨Elkies28.K28Z025.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145743 : Fin 149155) 916939
    Elkies28.K28Z025.datum007.translatedRoot Elkies28.K28Z025.datum008.translatedRoot Elkies28.K28Z025.datum009.translatedRoot
    Elkies28.K28Z025.datum007.exponent Elkies28.K28Z025.datum008.exponent Elkies28.K28Z025.datum009.exponent
    Elkies28.K28Z025.datum007.root Elkies28.K28Z025.datum008.root Elkies28.K28Z025.datum009.root
    72424 72425 72426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum007 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum007 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum007 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum008 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum008 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum008 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum009 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum009 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum009 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145743) =
      [(72424, 2), (72425, 2), (72426, 2)])

/-- Fully split scalar CSR row 145744, above 916973. -/
theorem row_145744 : ordinaryPi (FullData.A.row (145744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 916973) := ⟨Elkies28.K28Z025.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145744 : Fin 149155) 916973
    Elkies28.K28Z025.datum010.translatedRoot Elkies28.K28Z025.datum011.translatedRoot Elkies28.K28Z025.datum012.translatedRoot
    Elkies28.K28Z025.datum010.exponent Elkies28.K28Z025.datum011.exponent Elkies28.K28Z025.datum012.exponent
    Elkies28.K28Z025.datum010.root Elkies28.K28Z025.datum011.root Elkies28.K28Z025.datum012.root
    72427 72428 72429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum010 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum010 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum010 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum011 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum011 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum011 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum012 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum012 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum012 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145744) =
      [(72427, 2), (72428, 2), (72429, 2)])

/-- Fully split scalar CSR row 145745, above 917051. -/
theorem row_145745 : ordinaryPi (FullData.A.row (145745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 917051) := ⟨Elkies28.K28Z025.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145745 : Fin 149155) 917051
    Elkies28.K28Z025.datum016.translatedRoot Elkies28.K28Z025.datum017.translatedRoot Elkies28.K28Z025.datum018.translatedRoot
    Elkies28.K28Z025.datum016.exponent Elkies28.K28Z025.datum017.exponent Elkies28.K28Z025.datum018.exponent
    Elkies28.K28Z025.datum016.root Elkies28.K28Z025.datum017.root Elkies28.K28Z025.datum018.root
    72433 72434 72435
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum016 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum016 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum016 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum017 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum017 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum017 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum018 ∈ Elkies28.K28C362.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum018 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum018 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨72435, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145745) =
      [(72433, 2), (72434, 2), (72435, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
