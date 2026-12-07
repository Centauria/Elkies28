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
/-- Fully split scalar CSR row 143746, above 759659. -/
theorem row_143746 : ordinaryPi (FullData.A.row (143746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759659) := ⟨Elkies28.K28Z013.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143746 : Fin 149155) 759659
    Elkies28.K28Z013.datum279.translatedRoot Elkies28.K28Z013.datum280.translatedRoot Elkies28.K28Z013.datum281.translatedRoot
    Elkies28.K28Z013.datum279.exponent Elkies28.K28Z013.datum280.exponent Elkies28.K28Z013.datum281.exponent
    Elkies28.K28Z013.datum279.root Elkies28.K28Z013.datum280.root Elkies28.K28Z013.datum281.root
    60696 60697 60698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum279 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum279 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum279 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum280 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum280 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum280 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum281 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum281 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum281 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143746) =
      [(60696, 2), (60697, 2), (60698, 2)])

/-- Fully split scalar CSR row 143747, above 759701. -/
theorem row_143747 : ordinaryPi (FullData.A.row (143747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759701) := ⟨Elkies28.K28Z013.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143747 : Fin 149155) 759701
    Elkies28.K28Z013.datum284.translatedRoot Elkies28.K28Z013.datum285.translatedRoot Elkies28.K28Z013.datum286.translatedRoot
    Elkies28.K28Z013.datum284.exponent Elkies28.K28Z013.datum285.exponent Elkies28.K28Z013.datum286.exponent
    Elkies28.K28Z013.datum284.root Elkies28.K28Z013.datum285.root Elkies28.K28Z013.datum286.root
    60701 60702 60703
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum284 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum284 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum284 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum285 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum285 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum285 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum286 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum286 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum286 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60703, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143747) =
      [(60701, 2), (60702, 2), (60703, 2)])

/-- Fully split scalar CSR row 143748, above 759881. -/
theorem row_143748 : ordinaryPi (FullData.A.row (143748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759881) := ⟨Elkies28.K28Z013.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143748 : Fin 149155) 759881
    Elkies28.K28Z013.datum294.translatedRoot Elkies28.K28Z013.datum295.translatedRoot Elkies28.K28Z013.datum296.translatedRoot
    Elkies28.K28Z013.datum294.exponent Elkies28.K28Z013.datum295.exponent Elkies28.K28Z013.datum296.exponent
    Elkies28.K28Z013.datum294.root Elkies28.K28Z013.datum295.root Elkies28.K28Z013.datum296.root
    60711 60712 60713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum294 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum294 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum294 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum295 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum295 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum295 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum296 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum296 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum296 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143748) =
      [(60711, 2), (60712, 2), (60713, 2)])

/-- Fully split scalar CSR row 143749, above 759947. -/
theorem row_143749 : ordinaryPi (FullData.A.row (143749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759947) := ⟨Elkies28.K28Z013.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143749 : Fin 149155) 759947
    Elkies28.K28Z013.datum299.translatedRoot Elkies28.K28Z013.datum300.translatedRoot Elkies28.K28Z013.datum301.translatedRoot
    Elkies28.K28Z013.datum299.exponent Elkies28.K28Z013.datum300.exponent Elkies28.K28Z013.datum301.exponent
    Elkies28.K28Z013.datum299.root Elkies28.K28Z013.datum300.root Elkies28.K28Z013.datum301.root
    60716 60717 60718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum299 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum299 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum299 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum300 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum300 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum300 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum301 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum301 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum301 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143749) =
      [(60716, 2), (60717, 2), (60718, 2)])

/-- Fully split scalar CSR row 143750, above 759953. -/
theorem row_143750 : ordinaryPi (FullData.A.row (143750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759953) := ⟨Elkies28.K28Z013.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143750 : Fin 149155) 759953
    Elkies28.K28Z013.datum302.translatedRoot Elkies28.K28Z013.datum303.translatedRoot Elkies28.K28Z013.datum304.translatedRoot
    Elkies28.K28Z013.datum302.exponent Elkies28.K28Z013.datum303.exponent Elkies28.K28Z013.datum304.exponent
    Elkies28.K28Z013.datum302.root Elkies28.K28Z013.datum303.root Elkies28.K28Z013.datum304.root
    60719 60720 60721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum302 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum302 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum302 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum303 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum303 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum303 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum304 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum304 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum304 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143750) =
      [(60719, 2), (60720, 2), (60721, 2)])

/-- Fully split scalar CSR row 143751, above 759959. -/
theorem row_143751 : ordinaryPi (FullData.A.row (143751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759959) := ⟨Elkies28.K28Z013.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143751 : Fin 149155) 759959
    Elkies28.K28Z013.datum305.translatedRoot Elkies28.K28Z013.datum306.translatedRoot Elkies28.K28Z013.datum307.translatedRoot
    Elkies28.K28Z013.datum305.exponent Elkies28.K28Z013.datum306.exponent Elkies28.K28Z013.datum307.exponent
    Elkies28.K28Z013.datum305.root Elkies28.K28Z013.datum306.root Elkies28.K28Z013.datum307.root
    60722 60723 60724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum305 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum305 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum305 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum306 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum306 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum306 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum307 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum307 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum307 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143751) =
      [(60722, 2), (60723, 2), (60724, 2)])

/-- Fully split scalar CSR row 143752, above 759973. -/
theorem row_143752 : ordinaryPi (FullData.A.row (143752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759973) := ⟨Elkies28.K28Z013.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143752 : Fin 149155) 759973
    Elkies28.K28Z013.datum308.translatedRoot Elkies28.K28Z013.datum309.translatedRoot Elkies28.K28Z013.datum310.translatedRoot
    Elkies28.K28Z013.datum308.exponent Elkies28.K28Z013.datum309.exponent Elkies28.K28Z013.datum310.exponent
    Elkies28.K28Z013.datum308.root Elkies28.K28Z013.datum309.root Elkies28.K28Z013.datum310.root
    60725 60726 60727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum308 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum308 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum308 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum309 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum309 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum309 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum310 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum310 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum310 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143752) =
      [(60725, 2), (60726, 2), (60727, 2)])

/-- Fully split scalar CSR row 143753, above 760129. -/
theorem row_143753 : ordinaryPi (FullData.A.row (143753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 760129) := ⟨Elkies28.K28Z013.datum316.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143753 : Fin 149155) 760129
    Elkies28.K28Z013.datum316.translatedRoot Elkies28.K28Z013.datum317.translatedRoot Elkies28.K28Z013.datum318.translatedRoot
    Elkies28.K28Z013.datum316.exponent Elkies28.K28Z013.datum317.exponent Elkies28.K28Z013.datum318.exponent
    Elkies28.K28Z013.datum316.root Elkies28.K28Z013.datum317.root Elkies28.K28Z013.datum318.root
    60733 60734 60735
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum316 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum316 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum316 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum317 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum317 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum317 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum318 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum318 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum318 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60735, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143753) =
      [(60733, 2), (60734, 2), (60735, 2)])

/-- Fully split scalar CSR row 143754, above 760147. -/
theorem row_143754 : ordinaryPi (FullData.A.row (143754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 760147) := ⟨Elkies28.K28Z013.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143754 : Fin 149155) 760147
    Elkies28.K28Z013.datum319.translatedRoot Elkies28.K28Z013.datum320.translatedRoot Elkies28.K28Z013.datum321.translatedRoot
    Elkies28.K28Z013.datum319.exponent Elkies28.K28Z013.datum320.exponent Elkies28.K28Z013.datum321.exponent
    Elkies28.K28Z013.datum319.root Elkies28.K28Z013.datum320.root Elkies28.K28Z013.datum321.root
    60736 60737 60738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum319 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum319 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum319 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum320 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum320 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum320 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum321 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum321 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum321 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143754) =
      [(60736, 2), (60737, 2), (60738, 2)])

/-- Fully split scalar CSR row 143755, above 760297. -/
theorem row_143755 : ordinaryPi (FullData.A.row (143755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 760297) := ⟨Elkies28.K28Z013.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143755 : Fin 149155) 760297
    Elkies28.K28Z013.datum332.translatedRoot Elkies28.K28Z013.datum333.translatedRoot Elkies28.K28Z013.datum334.translatedRoot
    Elkies28.K28Z013.datum332.exponent Elkies28.K28Z013.datum333.exponent Elkies28.K28Z013.datum334.exponent
    Elkies28.K28Z013.datum332.root Elkies28.K28Z013.datum333.root Elkies28.K28Z013.datum334.root
    60749 60750 60751
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum332 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum332 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum332 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum333 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum333 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum333 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum334 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum334 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum334 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60751, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143755) =
      [(60749, 2), (60750, 2), (60751, 2)])

/-- Fully split scalar CSR row 143756, above 760301. -/
theorem row_143756 : ordinaryPi (FullData.A.row (143756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 760301) := ⟨Elkies28.K28Z013.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143756 : Fin 149155) 760301
    Elkies28.K28Z013.datum335.translatedRoot Elkies28.K28Z013.datum336.translatedRoot Elkies28.K28Z013.datum337.translatedRoot
    Elkies28.K28Z013.datum335.exponent Elkies28.K28Z013.datum336.exponent Elkies28.K28Z013.datum337.exponent
    Elkies28.K28Z013.datum335.root Elkies28.K28Z013.datum336.root Elkies28.K28Z013.datum337.root
    60752 60753 60754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum335 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum335 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum335 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum336 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum336 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum336 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum337 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum337 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum337 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143756) =
      [(60752, 2), (60753, 2), (60754, 2)])

/-- Fully split scalar CSR row 143757, above 760411. -/
theorem row_143757 : ordinaryPi (FullData.A.row (143757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 760411) := ⟨Elkies28.K28Z013.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143757 : Fin 149155) 760411
    Elkies28.K28Z013.datum340.translatedRoot Elkies28.K28Z013.datum341.translatedRoot Elkies28.K28Z013.datum342.translatedRoot
    Elkies28.K28Z013.datum340.exponent Elkies28.K28Z013.datum341.exponent Elkies28.K28Z013.datum342.exponent
    Elkies28.K28Z013.datum340.root Elkies28.K28Z013.datum341.root Elkies28.K28Z013.datum342.root
    60757 60758 60759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum340 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum340 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum340 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum341 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum341 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum341 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum342 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum342 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum342 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143757) =
      [(60757, 2), (60758, 2), (60759, 2)])

/-- Fully split scalar CSR row 143758, above 760579. -/
theorem row_143758 : ordinaryPi (FullData.A.row (143758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 760579) := ⟨Elkies28.K28Z013.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143758 : Fin 149155) 760579
    Elkies28.K28Z013.datum353.translatedRoot Elkies28.K28Z013.datum354.translatedRoot Elkies28.K28Z013.datum355.translatedRoot
    Elkies28.K28Z013.datum353.exponent Elkies28.K28Z013.datum354.exponent Elkies28.K28Z013.datum355.exponent
    Elkies28.K28Z013.datum353.root Elkies28.K28Z013.datum354.root Elkies28.K28Z013.datum355.root
    60770 60771 60772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum353 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum353 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum353 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum354 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum354 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum354 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum355 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum355 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum355 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143758) =
      [(60770, 2), (60771, 2), (60772, 2)])

/-- Fully split scalar CSR row 143759, above 760759. -/
theorem row_143759 : ordinaryPi (FullData.A.row (143759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 760759) := ⟨Elkies28.K28Z013.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143759 : Fin 149155) 760759
    Elkies28.K28Z013.datum362.translatedRoot Elkies28.K28Z013.datum363.translatedRoot Elkies28.K28Z013.datum364.translatedRoot
    Elkies28.K28Z013.datum362.exponent Elkies28.K28Z013.datum363.exponent Elkies28.K28Z013.datum364.exponent
    Elkies28.K28Z013.datum362.root Elkies28.K28Z013.datum363.root Elkies28.K28Z013.datum364.root
    60779 60780 60781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum362 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum362 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum362 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum363 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum363 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum363 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum364 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum364 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum364 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143759) =
      [(60779, 2), (60780, 2), (60781, 2)])

/-- Fully split scalar CSR row 143760, above 760951. -/
theorem row_143760 : ordinaryPi (FullData.A.row (143760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 760951) := ⟨Elkies28.K28Z013.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143760 : Fin 149155) 760951
    Elkies28.K28Z013.datum374.translatedRoot Elkies28.K28Z013.datum375.translatedRoot Elkies28.K28Z013.datum376.translatedRoot
    Elkies28.K28Z013.datum374.exponent Elkies28.K28Z013.datum375.exponent Elkies28.K28Z013.datum376.exponent
    Elkies28.K28Z013.datum374.root Elkies28.K28Z013.datum375.root Elkies28.K28Z013.datum376.root
    60791 60792 60793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum374 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum374 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum374 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum375 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum375 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum375 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum376 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum376 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum376 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143760) =
      [(60791, 2), (60792, 2), (60793, 2)])

/-- Fully split scalar CSR row 143761, above 761069. -/
theorem row_143761 : ordinaryPi (FullData.A.row (143761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761069) := ⟨Elkies28.K28Z013.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143761 : Fin 149155) 761069
    Elkies28.K28Z013.datum380.translatedRoot Elkies28.K28Z013.datum381.translatedRoot Elkies28.K28Z013.datum382.translatedRoot
    Elkies28.K28Z013.datum380.exponent Elkies28.K28Z013.datum381.exponent Elkies28.K28Z013.datum382.exponent
    Elkies28.K28Z013.datum380.root Elkies28.K28Z013.datum381.root Elkies28.K28Z013.datum382.root
    60797 60798 60799
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum380 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum380 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum380 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum381 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum381 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum381 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum382 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum382 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum382 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60799, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143761) =
      [(60797, 2), (60798, 2), (60799, 2)])

/-- Fully split scalar CSR row 143762, above 761249. -/
theorem row_143762 : ordinaryPi (FullData.A.row (143762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761249) := ⟨Elkies28.K28Z013.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143762 : Fin 149155) 761249
    Elkies28.K28Z013.datum390.translatedRoot Elkies28.K28Z013.datum391.translatedRoot Elkies28.K28Z013.datum392.translatedRoot
    Elkies28.K28Z013.datum390.exponent Elkies28.K28Z013.datum391.exponent Elkies28.K28Z013.datum392.exponent
    Elkies28.K28Z013.datum390.root Elkies28.K28Z013.datum391.root Elkies28.K28Z013.datum392.root
    60807 60808 60809
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum390 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum390 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum390 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum391 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum391 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum391 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum392 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum392 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum392 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60809, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143762) =
      [(60807, 2), (60808, 2), (60809, 2)])

/-- Fully split scalar CSR row 143763, above 761261. -/
theorem row_143763 : ordinaryPi (FullData.A.row (143763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761261) := ⟨Elkies28.K28Z013.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143763 : Fin 149155) 761261
    Elkies28.K28Z013.datum393.translatedRoot Elkies28.K28Z013.datum394.translatedRoot Elkies28.K28Z013.datum395.translatedRoot
    Elkies28.K28Z013.datum393.exponent Elkies28.K28Z013.datum394.exponent Elkies28.K28Z013.datum395.exponent
    Elkies28.K28Z013.datum393.root Elkies28.K28Z013.datum394.root Elkies28.K28Z013.datum395.root
    60810 60811 60812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum393 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum393 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum393 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum394 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum394 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum394 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum395 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum395 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum395 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143763) =
      [(60810, 2), (60811, 2), (60812, 2)])

/-- Fully split scalar CSR row 143764, above 761291. -/
theorem row_143764 : ordinaryPi (FullData.A.row (143764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761291) := ⟨Elkies28.K28Z013.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143764 : Fin 149155) 761291
    Elkies28.K28Z013.datum397.translatedRoot Elkies28.K28Z013.datum398.translatedRoot Elkies28.K28Z013.datum399.translatedRoot
    Elkies28.K28Z013.datum397.exponent Elkies28.K28Z013.datum398.exponent Elkies28.K28Z013.datum399.exponent
    Elkies28.K28Z013.datum397.root Elkies28.K28Z013.datum398.root Elkies28.K28Z013.datum399.root
    60814 60815 60816
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum397 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum397 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum397 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum398 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum398 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum398 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum399 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum399 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum399 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60816, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143764) =
      [(60814, 2), (60815, 2), (60816, 2)])

/-- Fully split scalar CSR row 143765, above 761357. -/
theorem row_143765 : ordinaryPi (FullData.A.row (143765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761357) := ⟨Elkies28.K28Z013.datum403.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143765 : Fin 149155) 761357
    Elkies28.K28Z013.datum403.translatedRoot Elkies28.K28Z013.datum404.translatedRoot Elkies28.K28Z013.datum405.translatedRoot
    Elkies28.K28Z013.datum403.exponent Elkies28.K28Z013.datum404.exponent Elkies28.K28Z013.datum405.exponent
    Elkies28.K28Z013.datum403.root Elkies28.K28Z013.datum404.root Elkies28.K28Z013.datum405.root
    60820 60821 60822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum403 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum403 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum403 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum404 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum404 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum404 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum405 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum405 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum405 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143765) =
      [(60820, 2), (60821, 2), (60822, 2)])

/-- Fully split scalar CSR row 143766, above 761417. -/
theorem row_143766 : ordinaryPi (FullData.A.row (143766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761417) := ⟨Elkies28.K28Z013.datum411.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143766 : Fin 149155) 761417
    Elkies28.K28Z013.datum411.translatedRoot Elkies28.K28Z013.datum412.translatedRoot Elkies28.K28Z013.datum413.translatedRoot
    Elkies28.K28Z013.datum411.exponent Elkies28.K28Z013.datum412.exponent Elkies28.K28Z013.datum413.exponent
    Elkies28.K28Z013.datum411.root Elkies28.K28Z013.datum412.root Elkies28.K28Z013.datum413.root
    60828 60829 60830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum411 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum411 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum411 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum412 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum412 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum412 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum413 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum413 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum413 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143766) =
      [(60828, 2), (60829, 2), (60830, 2)])

/-- Fully split scalar CSR row 143767, above 761471. -/
theorem row_143767 : ordinaryPi (FullData.A.row (143767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761471) := ⟨Elkies28.K28Z013.datum417.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143767 : Fin 149155) 761471
    Elkies28.K28Z013.datum417.translatedRoot Elkies28.K28Z013.datum418.translatedRoot Elkies28.K28Z013.datum419.translatedRoot
    Elkies28.K28Z013.datum417.exponent Elkies28.K28Z013.datum418.exponent Elkies28.K28Z013.datum419.exponent
    Elkies28.K28Z013.datum417.root Elkies28.K28Z013.datum418.root Elkies28.K28Z013.datum419.root
    60834 60835 60836
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum417 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum417 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum417 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum418 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum418 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum418 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum419 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum419 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum419 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60836, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143767) =
      [(60834, 2), (60835, 2), (60836, 2)])

/-- Fully split scalar CSR row 143768, above 761533. -/
theorem row_143768 : ordinaryPi (FullData.A.row (143768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761533) := ⟨Elkies28.K28Z013.datum423.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143768 : Fin 149155) 761533
    Elkies28.K28Z013.datum423.translatedRoot Elkies28.K28Z013.datum424.translatedRoot Elkies28.K28Z013.datum425.translatedRoot
    Elkies28.K28Z013.datum423.exponent Elkies28.K28Z013.datum424.exponent Elkies28.K28Z013.datum425.exponent
    Elkies28.K28Z013.datum423.root Elkies28.K28Z013.datum424.root Elkies28.K28Z013.datum425.root
    60840 60841 60842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum423 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum423 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum423 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum424 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum424 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum424 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum425 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum425 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum425 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143768) =
      [(60840, 2), (60841, 2), (60842, 2)])

/-- Fully split scalar CSR row 143769, above 761731. -/
theorem row_143769 : ordinaryPi (FullData.A.row (143769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761731) := ⟨Elkies28.K28Z013.datum436.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143769 : Fin 149155) 761731
    Elkies28.K28Z013.datum436.translatedRoot Elkies28.K28Z013.datum437.translatedRoot Elkies28.K28Z013.datum438.translatedRoot
    Elkies28.K28Z013.datum436.exponent Elkies28.K28Z013.datum437.exponent Elkies28.K28Z013.datum438.exponent
    Elkies28.K28Z013.datum436.root Elkies28.K28Z013.datum437.root Elkies28.K28Z013.datum438.root
    60853 60854 60855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum436 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum436 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum436 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum437 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum437 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum437 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum438 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum438 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum438 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143769) =
      [(60853, 2), (60854, 2), (60855, 2)])

/-- Fully split scalar CSR row 143770, above 761777. -/
theorem row_143770 : ordinaryPi (FullData.A.row (143770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761777) := ⟨Elkies28.K28Z013.datum440.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143770 : Fin 149155) 761777
    Elkies28.K28Z013.datum440.translatedRoot Elkies28.K28Z013.datum441.translatedRoot Elkies28.K28Z013.datum442.translatedRoot
    Elkies28.K28Z013.datum440.exponent Elkies28.K28Z013.datum441.exponent Elkies28.K28Z013.datum442.exponent
    Elkies28.K28Z013.datum440.root Elkies28.K28Z013.datum441.root Elkies28.K28Z013.datum442.root
    60857 60858 60859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum440 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum440 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum440 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum441 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum441 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum441 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum442 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum442 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum442 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143770) =
      [(60857, 2), (60858, 2), (60859, 2)])

/-- Fully split scalar CSR row 143771, above 761833. -/
theorem row_143771 : ordinaryPi (FullData.A.row (143771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761833) := ⟨Elkies28.K28Z013.datum445.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143771 : Fin 149155) 761833
    Elkies28.K28Z013.datum445.translatedRoot Elkies28.K28Z013.datum446.translatedRoot Elkies28.K28Z013.datum447.translatedRoot
    Elkies28.K28Z013.datum445.exponent Elkies28.K28Z013.datum446.exponent Elkies28.K28Z013.datum447.exponent
    Elkies28.K28Z013.datum445.root Elkies28.K28Z013.datum446.root Elkies28.K28Z013.datum447.root
    60862 60863 60864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum445 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum445 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum445 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum446 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum446 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum446 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum447 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum447 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum447 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143771) =
      [(60862, 2), (60863, 2), (60864, 2)])

/-- Fully split scalar CSR row 143772, above 761879. -/
theorem row_143772 : ordinaryPi (FullData.A.row (143772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761879) := ⟨Elkies28.K28Z013.datum450.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143772 : Fin 149155) 761879
    Elkies28.K28Z013.datum450.translatedRoot Elkies28.K28Z013.datum451.translatedRoot Elkies28.K28Z013.datum452.translatedRoot
    Elkies28.K28Z013.datum450.exponent Elkies28.K28Z013.datum451.exponent Elkies28.K28Z013.datum452.exponent
    Elkies28.K28Z013.datum450.root Elkies28.K28Z013.datum451.root Elkies28.K28Z013.datum452.root
    60867 60868 60869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum450 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum450 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum450 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum451 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum451 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum451 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum452 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum452 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum452 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143772) =
      [(60867, 2), (60868, 2), (60869, 2)])

/-- Fully split scalar CSR row 143773, above 761983. -/
theorem row_143773 : ordinaryPi (FullData.A.row (143773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 761983) := ⟨Elkies28.K28Z013.datum458.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143773 : Fin 149155) 761983
    Elkies28.K28Z013.datum458.translatedRoot Elkies28.K28Z013.datum459.translatedRoot Elkies28.K28Z013.datum460.translatedRoot
    Elkies28.K28Z013.datum458.exponent Elkies28.K28Z013.datum459.exponent Elkies28.K28Z013.datum460.exponent
    Elkies28.K28Z013.datum458.root Elkies28.K28Z013.datum459.root Elkies28.K28Z013.datum460.root
    60875 60876 60877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum458 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum458 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum458 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum459 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum459 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum459 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum460 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum460 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum460 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143773) =
      [(60875, 2), (60876, 2), (60877, 2)])

/-- Fully split scalar CSR row 143774, above 762101. -/
theorem row_143774 : ordinaryPi (FullData.A.row (143774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 762101) := ⟨Elkies28.K28Z013.datum468.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143774 : Fin 149155) 762101
    Elkies28.K28Z013.datum468.translatedRoot Elkies28.K28Z013.datum469.translatedRoot Elkies28.K28Z013.datum470.translatedRoot
    Elkies28.K28Z013.datum468.exponent Elkies28.K28Z013.datum469.exponent Elkies28.K28Z013.datum470.exponent
    Elkies28.K28Z013.datum468.root Elkies28.K28Z013.datum469.root Elkies28.K28Z013.datum470.root
    60885 60886 60887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum468 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum468 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum468 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum469 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum469 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum469 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum470 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum470 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum470 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143774) =
      [(60885, 2), (60886, 2), (60887, 2)])

/-- Fully split scalar CSR row 143775, above 762187. -/
theorem row_143775 : ordinaryPi (FullData.A.row (143775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 762187) := ⟨Elkies28.K28Z013.datum471.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143775 : Fin 149155) 762187
    Elkies28.K28Z013.datum471.translatedRoot Elkies28.K28Z013.datum472.translatedRoot Elkies28.K28Z013.datum473.translatedRoot
    Elkies28.K28Z013.datum471.exponent Elkies28.K28Z013.datum472.exponent Elkies28.K28Z013.datum473.exponent
    Elkies28.K28Z013.datum471.root Elkies28.K28Z013.datum472.root Elkies28.K28Z013.datum473.root
    60888 60889 60890
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum471 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum471 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum471 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum472 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum472 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum472 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum473 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum473 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum473 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60890, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143775) =
      [(60888, 2), (60889, 2), (60890, 2)])

/-- Fully split scalar CSR row 143776, above 762329. -/
theorem row_143776 : ordinaryPi (FullData.A.row (143776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 762329) := ⟨Elkies28.K28Z013.datum478.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143776 : Fin 149155) 762329
    Elkies28.K28Z013.datum478.translatedRoot Elkies28.K28Z013.datum479.translatedRoot Elkies28.K28Z013.datum480.translatedRoot
    Elkies28.K28Z013.datum478.exponent Elkies28.K28Z013.datum479.exponent Elkies28.K28Z013.datum480.exponent
    Elkies28.K28Z013.datum478.root Elkies28.K28Z013.datum479.root Elkies28.K28Z013.datum480.root
    60895 60896 60897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum478 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum478 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum478 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum479 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum479 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum479 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum480 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum480 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum480 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143776) =
      [(60895, 2), (60896, 2), (60897, 2)])

/-- Fully split scalar CSR row 143777, above 762401. -/
theorem row_143777 : ordinaryPi (FullData.A.row (143777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 762401) := ⟨Elkies28.K28Z013.datum485.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143777 : Fin 149155) 762401
    Elkies28.K28Z013.datum485.translatedRoot Elkies28.K28Z013.datum486.translatedRoot Elkies28.K28Z013.datum487.translatedRoot
    Elkies28.K28Z013.datum485.exponent Elkies28.K28Z013.datum486.exponent Elkies28.K28Z013.datum487.exponent
    Elkies28.K28Z013.datum485.root Elkies28.K28Z013.datum486.root Elkies28.K28Z013.datum487.root
    60902 60903 60904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum485 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum485 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum485 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum486 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum486 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum486 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum487 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum487 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum487 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143777) =
      [(60902, 2), (60903, 2), (60904, 2)])

/-- Fully split scalar CSR row 143778, above 762409. -/
theorem row_143778 : ordinaryPi (FullData.A.row (143778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 762409) := ⟨Elkies28.K28Z013.datum488.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143778 : Fin 149155) 762409
    Elkies28.K28Z013.datum488.translatedRoot Elkies28.K28Z013.datum489.translatedRoot Elkies28.K28Z013.datum490.translatedRoot
    Elkies28.K28Z013.datum488.exponent Elkies28.K28Z013.datum489.exponent Elkies28.K28Z013.datum490.exponent
    Elkies28.K28Z013.datum488.root Elkies28.K28Z013.datum489.root Elkies28.K28Z013.datum490.root
    60905 60906 60907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum488 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum488 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum488 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum489 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum489 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum489 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum490 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum490 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum490 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143778) =
      [(60905, 2), (60906, 2), (60907, 2)])

/-- Fully split scalar CSR row 143779, above 762499. -/
theorem row_143779 : ordinaryPi (FullData.A.row (143779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 762499) := ⟨Elkies28.K28Z013.datum493.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143779 : Fin 149155) 762499
    Elkies28.K28Z013.datum493.translatedRoot Elkies28.K28Z013.datum494.translatedRoot Elkies28.K28Z013.datum495.translatedRoot
    Elkies28.K28Z013.datum493.exponent Elkies28.K28Z013.datum494.exponent Elkies28.K28Z013.datum495.exponent
    Elkies28.K28Z013.datum493.root Elkies28.K28Z013.datum494.root Elkies28.K28Z013.datum495.root
    60910 60911 60912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum493 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum493 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum493 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum494 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum494 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum494 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum495 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum495 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum495 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143779) =
      [(60910, 2), (60911, 2), (60912, 2)])

/-- Fully split scalar CSR row 143780, above 762737. -/
theorem row_143780 : ordinaryPi (FullData.A.row (143780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 762737) := ⟨Elkies28.K28Z013.datum504.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143780 : Fin 149155) 762737
    Elkies28.K28Z013.datum504.translatedRoot Elkies28.K28Z013.datum505.translatedRoot Elkies28.K28Z013.datum506.translatedRoot
    Elkies28.K28Z013.datum504.exponent Elkies28.K28Z013.datum505.exponent Elkies28.K28Z013.datum506.exponent
    Elkies28.K28Z013.datum504.root Elkies28.K28Z013.datum505.root Elkies28.K28Z013.datum506.root
    60921 60922 60923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum504 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum504 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum504 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum505 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum505 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum505 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum506 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum506 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum506 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143780) =
      [(60921, 2), (60922, 2), (60923, 2)])

/-- Fully split scalar CSR row 143781, above 762743. -/
theorem row_143781 : ordinaryPi (FullData.A.row (143781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 762743) := ⟨Elkies28.K28Z013.datum507.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143781 : Fin 149155) 762743
    Elkies28.K28Z013.datum507.translatedRoot Elkies28.K28Z013.datum508.translatedRoot Elkies28.K28Z013.datum509.translatedRoot
    Elkies28.K28Z013.datum507.exponent Elkies28.K28Z013.datum508.exponent Elkies28.K28Z013.datum509.exponent
    Elkies28.K28Z013.datum507.root Elkies28.K28Z013.datum508.root Elkies28.K28Z013.datum509.root
    60924 60925 60926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum507 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum507 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum507 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum508 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum508 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum508 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum509 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum509 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum509 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143781) =
      [(60924, 2), (60925, 2), (60926, 2)])

/-- Fully split scalar CSR row 143782, above 762893. -/
theorem row_143782 : ordinaryPi (FullData.A.row (143782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 762893) := ⟨Elkies28.K28Z013.datum515.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143782 : Fin 149155) 762893
    Elkies28.K28Z013.datum515.translatedRoot Elkies28.K28Z013.datum516.translatedRoot Elkies28.K28Z013.datum517.translatedRoot
    Elkies28.K28Z013.datum515.exponent Elkies28.K28Z013.datum516.exponent Elkies28.K28Z013.datum517.exponent
    Elkies28.K28Z013.datum515.root Elkies28.K28Z013.datum516.root Elkies28.K28Z013.datum517.root
    60932 60933 60934
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum515 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum515 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum515 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum516 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum516 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum516 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum517 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum517 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum517 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60934, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143782) =
      [(60932, 2), (60933, 2), (60934, 2)])

/-- Fully split scalar CSR row 143783, above 762899. -/
theorem row_143783 : ordinaryPi (FullData.A.row (143783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 762899) := ⟨Elkies28.K28Z013.datum518.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143783 : Fin 149155) 762899
    Elkies28.K28Z013.datum518.translatedRoot Elkies28.K28Z013.datum519.translatedRoot Elkies28.K28Z013.datum520.translatedRoot
    Elkies28.K28Z013.datum518.exponent Elkies28.K28Z013.datum519.exponent Elkies28.K28Z013.datum520.exponent
    Elkies28.K28Z013.datum518.root Elkies28.K28Z013.datum519.root Elkies28.K28Z013.datum520.root
    60935 60936 60937
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum518 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum518 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum518 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum519 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum519 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum519 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum520 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum520 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum520 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60937, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143783) =
      [(60935, 2), (60936, 2), (60937, 2)])

/-- Fully split scalar CSR row 143784, above 762959. -/
theorem row_143784 : ordinaryPi (FullData.A.row (143784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 762959) := ⟨Elkies28.K28Z013.datum524.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143784 : Fin 149155) 762959
    Elkies28.K28Z013.datum524.translatedRoot Elkies28.K28Z013.datum525.translatedRoot Elkies28.K28Z013.datum526.translatedRoot
    Elkies28.K28Z013.datum524.exponent Elkies28.K28Z013.datum525.exponent Elkies28.K28Z013.datum526.exponent
    Elkies28.K28Z013.datum524.root Elkies28.K28Z013.datum525.root Elkies28.K28Z013.datum526.root
    60941 60942 60943
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum524 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum524 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum524 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum525 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum525 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum525 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum526 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum526 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum526 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60943, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143784) =
      [(60941, 2), (60942, 2), (60943, 2)])

/-- Fully split scalar CSR row 143785, above 763001. -/
theorem row_143785 : ordinaryPi (FullData.A.row (143785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763001) := ⟨Elkies28.K28Z013.datum528.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143785 : Fin 149155) 763001
    Elkies28.K28Z013.datum528.translatedRoot Elkies28.K28Z013.datum529.translatedRoot Elkies28.K28Z013.datum530.translatedRoot
    Elkies28.K28Z013.datum528.exponent Elkies28.K28Z013.datum529.exponent Elkies28.K28Z013.datum530.exponent
    Elkies28.K28Z013.datum528.root Elkies28.K28Z013.datum529.root Elkies28.K28Z013.datum530.root
    60945 60946 60947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum528 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum528 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum528 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum529 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum529 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum529 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum530 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum530 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum530 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143785) =
      [(60945, 2), (60946, 2), (60947, 2)])

/-- Fully split scalar CSR row 143786, above 763027. -/
theorem row_143786 : ordinaryPi (FullData.A.row (143786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763027) := ⟨Elkies28.K28Z013.datum532.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143786 : Fin 149155) 763027
    Elkies28.K28Z013.datum532.translatedRoot Elkies28.K28Z013.datum533.translatedRoot Elkies28.K28Z013.datum534.translatedRoot
    Elkies28.K28Z013.datum532.exponent Elkies28.K28Z013.datum533.exponent Elkies28.K28Z013.datum534.exponent
    Elkies28.K28Z013.datum532.root Elkies28.K28Z013.datum533.root Elkies28.K28Z013.datum534.root
    60949 60950 60951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum532 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum532 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum532 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum533 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum533 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum533 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum534 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum534 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum534 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143786) =
      [(60949, 2), (60950, 2), (60951, 2)])

/-- Fully split scalar CSR row 143787, above 763039. -/
theorem row_143787 : ordinaryPi (FullData.A.row (143787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763039) := ⟨Elkies28.K28Z013.datum536.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143787 : Fin 149155) 763039
    Elkies28.K28Z013.datum536.translatedRoot Elkies28.K28Z013.datum537.translatedRoot Elkies28.K28Z013.datum538.translatedRoot
    Elkies28.K28Z013.datum536.exponent Elkies28.K28Z013.datum537.exponent Elkies28.K28Z013.datum538.exponent
    Elkies28.K28Z013.datum536.root Elkies28.K28Z013.datum537.root Elkies28.K28Z013.datum538.root
    60953 60954 60955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum536 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum536 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum536 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum537 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum537 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum537 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum538 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum538 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum538 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143787) =
      [(60953, 2), (60954, 2), (60955, 2)])

/-- Fully split scalar CSR row 143788, above 763067. -/
theorem row_143788 : ordinaryPi (FullData.A.row (143788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763067) := ⟨Elkies28.K28Z013.datum539.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143788 : Fin 149155) 763067
    Elkies28.K28Z013.datum539.translatedRoot Elkies28.K28Z013.datum540.translatedRoot Elkies28.K28Z013.datum541.translatedRoot
    Elkies28.K28Z013.datum539.exponent Elkies28.K28Z013.datum540.exponent Elkies28.K28Z013.datum541.exponent
    Elkies28.K28Z013.datum539.root Elkies28.K28Z013.datum540.root Elkies28.K28Z013.datum541.root
    60956 60957 60958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum539 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum539 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum539 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum540 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum540 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum540 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum541 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum541 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum541 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143788) =
      [(60956, 2), (60957, 2), (60958, 2)])

/-- Fully split scalar CSR row 143789, above 763141. -/
theorem row_143789 : ordinaryPi (FullData.A.row (143789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763141) := ⟨Elkies28.K28Z013.datum545.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143789 : Fin 149155) 763141
    Elkies28.K28Z013.datum545.translatedRoot Elkies28.K28Z013.datum546.translatedRoot Elkies28.K28Z013.datum547.translatedRoot
    Elkies28.K28Z013.datum545.exponent Elkies28.K28Z013.datum546.exponent Elkies28.K28Z013.datum547.exponent
    Elkies28.K28Z013.datum545.root Elkies28.K28Z013.datum546.root Elkies28.K28Z013.datum547.root
    60962 60963 60964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum545 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum545 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum545 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum546 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum546 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum546 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum547 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum547 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum547 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143789) =
      [(60962, 2), (60963, 2), (60964, 2)])

/-- Fully split scalar CSR row 143790, above 763159. -/
theorem row_143790 : ordinaryPi (FullData.A.row (143790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763159) := ⟨Elkies28.K28Z013.datum549.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143790 : Fin 149155) 763159
    Elkies28.K28Z013.datum549.translatedRoot Elkies28.K28Z013.datum550.translatedRoot Elkies28.K28Z013.datum551.translatedRoot
    Elkies28.K28Z013.datum549.exponent Elkies28.K28Z013.datum550.exponent Elkies28.K28Z013.datum551.exponent
    Elkies28.K28Z013.datum549.root Elkies28.K28Z013.datum550.root Elkies28.K28Z013.datum551.root
    60966 60967 60968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum549 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum549 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum549 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum550 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum550 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum550 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum551 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum551 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum551 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143790) =
      [(60966, 2), (60967, 2), (60968, 2)])

/-- Fully split scalar CSR row 143791, above 763183. -/
theorem row_143791 : ordinaryPi (FullData.A.row (143791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763183) := ⟨Elkies28.K28Z013.datum552.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143791 : Fin 149155) 763183
    Elkies28.K28Z013.datum552.translatedRoot Elkies28.K28Z013.datum553.translatedRoot Elkies28.K28Z013.datum554.translatedRoot
    Elkies28.K28Z013.datum552.exponent Elkies28.K28Z013.datum553.exponent Elkies28.K28Z013.datum554.exponent
    Elkies28.K28Z013.datum552.root Elkies28.K28Z013.datum553.root Elkies28.K28Z013.datum554.root
    60969 60970 60971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum552 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum552 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum552 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum553 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum553 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum553 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum554 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum554 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum554 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143791) =
      [(60969, 2), (60970, 2), (60971, 2)])

/-- Fully split scalar CSR row 143792, above 763223. -/
theorem row_143792 : ordinaryPi (FullData.A.row (143792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763223) := ⟨Elkies28.K28Z013.datum555.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143792 : Fin 149155) 763223
    Elkies28.K28Z013.datum555.translatedRoot Elkies28.K28Z013.datum556.translatedRoot Elkies28.K28Z013.datum557.translatedRoot
    Elkies28.K28Z013.datum555.exponent Elkies28.K28Z013.datum556.exponent Elkies28.K28Z013.datum557.exponent
    Elkies28.K28Z013.datum555.root Elkies28.K28Z013.datum556.root Elkies28.K28Z013.datum557.root
    60972 60973 60974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum555 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum555 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum555 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum556 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum556 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum556 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum557 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum557 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum557 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143792) =
      [(60972, 2), (60973, 2), (60974, 2)])

/-- Fully split scalar CSR row 143793, above 763339. -/
theorem row_143793 : ordinaryPi (FullData.A.row (143793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763339) := ⟨Elkies28.K28Z013.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143793 : Fin 149155) 763339
    Elkies28.K28Z013.datum562.translatedRoot Elkies28.K28Z013.datum563.translatedRoot Elkies28.K28Z013.datum564.translatedRoot
    Elkies28.K28Z013.datum562.exponent Elkies28.K28Z013.datum563.exponent Elkies28.K28Z013.datum564.exponent
    Elkies28.K28Z013.datum562.root Elkies28.K28Z013.datum563.root Elkies28.K28Z013.datum564.root
    60979 60980 60981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum562 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum562 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum562 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum563 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum563 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum563 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum564 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum564 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum564 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143793) =
      [(60979, 2), (60980, 2), (60981, 2)])

/-- Fully split scalar CSR row 143794, above 763349. -/
theorem row_143794 : ordinaryPi (FullData.A.row (143794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763349) := ⟨Elkies28.K28Z013.datum565.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143794 : Fin 149155) 763349
    Elkies28.K28Z013.datum565.translatedRoot Elkies28.K28Z013.datum566.translatedRoot Elkies28.K28Z013.datum567.translatedRoot
    Elkies28.K28Z013.datum565.exponent Elkies28.K28Z013.datum566.exponent Elkies28.K28Z013.datum567.exponent
    Elkies28.K28Z013.datum565.root Elkies28.K28Z013.datum566.root Elkies28.K28Z013.datum567.root
    60982 60983 60984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum565 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum565 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum565 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum566 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum566 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum566 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum567 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum567 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum567 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143794) =
      [(60982, 2), (60983, 2), (60984, 2)])

/-- Fully split scalar CSR row 143795, above 763369. -/
theorem row_143795 : ordinaryPi (FullData.A.row (143795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763369) := ⟨Elkies28.K28Z013.datum568.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143795 : Fin 149155) 763369
    Elkies28.K28Z013.datum568.translatedRoot Elkies28.K28Z013.datum569.translatedRoot Elkies28.K28Z013.datum570.translatedRoot
    Elkies28.K28Z013.datum568.exponent Elkies28.K28Z013.datum569.exponent Elkies28.K28Z013.datum570.exponent
    Elkies28.K28Z013.datum568.root Elkies28.K28Z013.datum569.root Elkies28.K28Z013.datum570.root
    60985 60986 60987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum568 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum568 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum568 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum569 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum569 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum569 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum570 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum570 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum570 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143795) =
      [(60985, 2), (60986, 2), (60987, 2)])

/-- Fully split scalar CSR row 143796, above 763381. -/
theorem row_143796 : ordinaryPi (FullData.A.row (143796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763381) := ⟨Elkies28.K28Z013.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143796 : Fin 149155) 763381
    Elkies28.K28Z013.datum571.translatedRoot Elkies28.K28Z013.datum572.translatedRoot Elkies28.K28Z013.datum573.translatedRoot
    Elkies28.K28Z013.datum571.exponent Elkies28.K28Z013.datum572.exponent Elkies28.K28Z013.datum573.exponent
    Elkies28.K28Z013.datum571.root Elkies28.K28Z013.datum572.root Elkies28.K28Z013.datum573.root
    60988 60989 60990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum571 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum571 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum571 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum572 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum572 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum572 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum573 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum573 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum573 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143796) =
      [(60988, 2), (60989, 2), (60990, 2)])

/-- Fully split scalar CSR row 143797, above 763493. -/
theorem row_143797 : ordinaryPi (FullData.A.row (143797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763493) := ⟨Elkies28.K28Z013.datum578.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143797 : Fin 149155) 763493
    Elkies28.K28Z013.datum578.translatedRoot Elkies28.K28Z013.datum579.translatedRoot Elkies28.K28Z013.datum580.translatedRoot
    Elkies28.K28Z013.datum578.exponent Elkies28.K28Z013.datum579.exponent Elkies28.K28Z013.datum580.exponent
    Elkies28.K28Z013.datum578.root Elkies28.K28Z013.datum579.root Elkies28.K28Z013.datum580.root
    60995 60996 60997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum578 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum578 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum578 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum579 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum579 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum579 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum580 ∈ Elkies28.K28C304.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum580 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum580 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143797) =
      [(60995, 2), (60996, 2), (60997, 2)])

/-- Fully split scalar CSR row 143798, above 763649. -/
theorem row_143798 : ordinaryPi (FullData.A.row (143798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763649) := ⟨Elkies28.K28Z013.datum584.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143798 : Fin 149155) 763649
    Elkies28.K28Z013.datum584.translatedRoot Elkies28.K28Z013.datum585.translatedRoot Elkies28.K28Z013.datum586.translatedRoot
    Elkies28.K28Z013.datum584.exponent Elkies28.K28Z013.datum585.exponent Elkies28.K28Z013.datum586.exponent
    Elkies28.K28Z013.datum584.root Elkies28.K28Z013.datum585.root Elkies28.K28Z013.datum586.root
    61001 61002 61003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum584 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum584 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum584 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum585 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum585 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum585 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum586 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum586 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum586 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143798) =
      [(61001, 2), (61002, 2), (61003, 2)])

/-- Fully split scalar CSR row 143799, above 763673. -/
theorem row_143799 : ordinaryPi (FullData.A.row (143799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763673) := ⟨Elkies28.K28Z013.datum587.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143799 : Fin 149155) 763673
    Elkies28.K28Z013.datum587.translatedRoot Elkies28.K28Z013.datum588.translatedRoot Elkies28.K28Z013.datum589.translatedRoot
    Elkies28.K28Z013.datum587.exponent Elkies28.K28Z013.datum588.exponent Elkies28.K28Z013.datum589.exponent
    Elkies28.K28Z013.datum587.root Elkies28.K28Z013.datum588.root Elkies28.K28Z013.datum589.root
    61004 61005 61006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum587 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum587 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum587 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum588 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum588 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum588 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum589 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum589 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum589 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143799) =
      [(61004, 2), (61005, 2), (61006, 2)])

/-- Fully split scalar CSR row 143800, above 763811. -/
theorem row_143800 : ordinaryPi (FullData.A.row (143800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763811) := ⟨Elkies28.K28Z013.datum593.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143800 : Fin 149155) 763811
    Elkies28.K28Z013.datum593.translatedRoot Elkies28.K28Z013.datum594.translatedRoot Elkies28.K28Z013.datum595.translatedRoot
    Elkies28.K28Z013.datum593.exponent Elkies28.K28Z013.datum594.exponent Elkies28.K28Z013.datum595.exponent
    Elkies28.K28Z013.datum593.root Elkies28.K28Z013.datum594.root Elkies28.K28Z013.datum595.root
    61010 61011 61012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum593 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum593 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum593 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum594 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum594 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum594 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum595 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum595 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum595 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143800) =
      [(61010, 2), (61011, 2), (61012, 2)])

/-- Fully split scalar CSR row 143801, above 763921. -/
theorem row_143801 : ordinaryPi (FullData.A.row (143801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763921) := ⟨Elkies28.K28Z013.datum602.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143801 : Fin 149155) 763921
    Elkies28.K28Z013.datum602.translatedRoot Elkies28.K28Z013.datum603.translatedRoot Elkies28.K28Z013.datum604.translatedRoot
    Elkies28.K28Z013.datum602.exponent Elkies28.K28Z013.datum603.exponent Elkies28.K28Z013.datum604.exponent
    Elkies28.K28Z013.datum602.root Elkies28.K28Z013.datum603.root Elkies28.K28Z013.datum604.root
    61019 61020 61021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum602 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum602 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum602 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum603 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum603 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum603 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum604 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum604 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum604 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143801) =
      [(61019, 2), (61020, 2), (61021, 2)])

/-- Fully split scalar CSR row 143802, above 763957. -/
theorem row_143802 : ordinaryPi (FullData.A.row (143802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 763957) := ⟨Elkies28.K28Z013.datum608.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143802 : Fin 149155) 763957
    Elkies28.K28Z013.datum608.translatedRoot Elkies28.K28Z013.datum609.translatedRoot Elkies28.K28Z013.datum610.translatedRoot
    Elkies28.K28Z013.datum608.exponent Elkies28.K28Z013.datum609.exponent Elkies28.K28Z013.datum610.exponent
    Elkies28.K28Z013.datum608.root Elkies28.K28Z013.datum609.root Elkies28.K28Z013.datum610.root
    61025 61026 61027
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum608 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum608 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum608 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum609 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum609 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum609 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum610 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum610 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum610 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61027, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143802) =
      [(61025, 2), (61026, 2), (61027, 2)])

/-- Fully split scalar CSR row 143803, above 764051. -/
theorem row_143803 : ordinaryPi (FullData.A.row (143803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 764051) := ⟨Elkies28.K28Z013.datum617.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143803 : Fin 149155) 764051
    Elkies28.K28Z013.datum617.translatedRoot Elkies28.K28Z013.datum618.translatedRoot Elkies28.K28Z013.datum619.translatedRoot
    Elkies28.K28Z013.datum617.exponent Elkies28.K28Z013.datum618.exponent Elkies28.K28Z013.datum619.exponent
    Elkies28.K28Z013.datum617.root Elkies28.K28Z013.datum618.root Elkies28.K28Z013.datum619.root
    61034 61035 61036
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum617 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum617 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum617 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum618 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum618 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum618 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum619 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum619 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum619 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61036, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143803) =
      [(61034, 2), (61035, 2), (61036, 2)])

/-- Fully split scalar CSR row 143804, above 764059. -/
theorem row_143804 : ordinaryPi (FullData.A.row (143804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 764059) := ⟨Elkies28.K28Z013.datum620.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143804 : Fin 149155) 764059
    Elkies28.K28Z013.datum620.translatedRoot Elkies28.K28Z013.datum621.translatedRoot Elkies28.K28Z013.datum622.translatedRoot
    Elkies28.K28Z013.datum620.exponent Elkies28.K28Z013.datum621.exponent Elkies28.K28Z013.datum622.exponent
    Elkies28.K28Z013.datum620.root Elkies28.K28Z013.datum621.root Elkies28.K28Z013.datum622.root
    61037 61038 61039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum620 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum620 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum620 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum621 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum621 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum621 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum622 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum622 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum622 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143804) =
      [(61037, 2), (61038, 2), (61039, 2)])

/-- Fully split scalar CSR row 143805, above 764587. -/
theorem row_143805 : ordinaryPi (FullData.A.row (143805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 764587) := ⟨Elkies28.K28Z013.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143805 : Fin 149155) 764587
    Elkies28.K28Z013.datum642.translatedRoot Elkies28.K28Z013.datum643.translatedRoot Elkies28.K28Z013.datum644.translatedRoot
    Elkies28.K28Z013.datum642.exponent Elkies28.K28Z013.datum643.exponent Elkies28.K28Z013.datum644.exponent
    Elkies28.K28Z013.datum642.root Elkies28.K28Z013.datum643.root Elkies28.K28Z013.datum644.root
    61059 61060 61061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum642 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum642 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum642 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum643 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum643 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum643 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum644 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum644 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum644 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143805) =
      [(61059, 2), (61060, 2), (61061, 2)])

/-- Fully split scalar CSR row 143806, above 764789. -/
theorem row_143806 : ordinaryPi (FullData.A.row (143806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 764789) := ⟨Elkies28.K28Z013.datum653.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143806 : Fin 149155) 764789
    Elkies28.K28Z013.datum653.translatedRoot Elkies28.K28Z013.datum654.translatedRoot Elkies28.K28Z013.datum655.translatedRoot
    Elkies28.K28Z013.datum653.exponent Elkies28.K28Z013.datum654.exponent Elkies28.K28Z013.datum655.exponent
    Elkies28.K28Z013.datum653.root Elkies28.K28Z013.datum654.root Elkies28.K28Z013.datum655.root
    61070 61071 61072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum653 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum653 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum653 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum654 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum654 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum654 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum655 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum655 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum655 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143806) =
      [(61070, 2), (61071, 2), (61072, 2)])

/-- Fully split scalar CSR row 143807, above 765007. -/
theorem row_143807 : ordinaryPi (FullData.A.row (143807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765007) := ⟨Elkies28.K28Z013.datum665.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143807 : Fin 149155) 765007
    Elkies28.K28Z013.datum665.translatedRoot Elkies28.K28Z013.datum666.translatedRoot Elkies28.K28Z013.datum667.translatedRoot
    Elkies28.K28Z013.datum665.exponent Elkies28.K28Z013.datum666.exponent Elkies28.K28Z013.datum667.exponent
    Elkies28.K28Z013.datum665.root Elkies28.K28Z013.datum666.root Elkies28.K28Z013.datum667.root
    61082 61083 61084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum665 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum665 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum665 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum666 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum666 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum666 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum667 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum667 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum667 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143807) =
      [(61082, 2), (61083, 2), (61084, 2)])

/-- Fully split scalar CSR row 143808, above 765031. -/
theorem row_143808 : ordinaryPi (FullData.A.row (143808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765031) := ⟨Elkies28.K28Z013.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143808 : Fin 149155) 765031
    Elkies28.K28Z013.datum668.translatedRoot Elkies28.K28Z013.datum669.translatedRoot Elkies28.K28Z013.datum670.translatedRoot
    Elkies28.K28Z013.datum668.exponent Elkies28.K28Z013.datum669.exponent Elkies28.K28Z013.datum670.exponent
    Elkies28.K28Z013.datum668.root Elkies28.K28Z013.datum669.root Elkies28.K28Z013.datum670.root
    61085 61086 61087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum668 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum668 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum668 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum669 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum669 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum669 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum670 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum670 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum670 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143808) =
      [(61085, 2), (61086, 2), (61087, 2)])

/-- Fully split scalar CSR row 143809, above 765043. -/
theorem row_143809 : ordinaryPi (FullData.A.row (143809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765043) := ⟨Elkies28.K28Z013.datum672.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143809 : Fin 149155) 765043
    Elkies28.K28Z013.datum672.translatedRoot Elkies28.K28Z013.datum673.translatedRoot Elkies28.K28Z013.datum674.translatedRoot
    Elkies28.K28Z013.datum672.exponent Elkies28.K28Z013.datum673.exponent Elkies28.K28Z013.datum674.exponent
    Elkies28.K28Z013.datum672.root Elkies28.K28Z013.datum673.root Elkies28.K28Z013.datum674.root
    61089 61090 61091
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum672 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum672 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum672 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum673 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum673 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum673 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum674 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum674 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum674 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61091, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143809) =
      [(61089, 2), (61090, 2), (61091, 2)])

/-- Fully split scalar CSR row 143810, above 765059. -/
theorem row_143810 : ordinaryPi (FullData.A.row (143810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765059) := ⟨Elkies28.K28Z013.datum676.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143810 : Fin 149155) 765059
    Elkies28.K28Z013.datum676.translatedRoot Elkies28.K28Z013.datum677.translatedRoot Elkies28.K28Z013.datum678.translatedRoot
    Elkies28.K28Z013.datum676.exponent Elkies28.K28Z013.datum677.exponent Elkies28.K28Z013.datum678.exponent
    Elkies28.K28Z013.datum676.root Elkies28.K28Z013.datum677.root Elkies28.K28Z013.datum678.root
    61093 61094 61095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum676 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum676 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum676 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum677 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum677 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum677 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum678 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum678 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum678 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143810) =
      [(61093, 2), (61094, 2), (61095, 2)])

/-- Fully split scalar CSR row 143811, above 765109. -/
theorem row_143811 : ordinaryPi (FullData.A.row (143811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765109) := ⟨Elkies28.K28Z013.datum681.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143811 : Fin 149155) 765109
    Elkies28.K28Z013.datum681.translatedRoot Elkies28.K28Z013.datum682.translatedRoot Elkies28.K28Z013.datum683.translatedRoot
    Elkies28.K28Z013.datum681.exponent Elkies28.K28Z013.datum682.exponent Elkies28.K28Z013.datum683.exponent
    Elkies28.K28Z013.datum681.root Elkies28.K28Z013.datum682.root Elkies28.K28Z013.datum683.root
    61098 61099 61100
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum681 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum681 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum681 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum682 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum682 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum682 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum683 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum683 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum683 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61100, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143811) =
      [(61098, 2), (61099, 2), (61100, 2)])

/-- Fully split scalar CSR row 143812, above 765131. -/
theorem row_143812 : ordinaryPi (FullData.A.row (143812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765131) := ⟨Elkies28.K28Z013.datum684.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143812 : Fin 149155) 765131
    Elkies28.K28Z013.datum684.translatedRoot Elkies28.K28Z013.datum685.translatedRoot Elkies28.K28Z013.datum686.translatedRoot
    Elkies28.K28Z013.datum684.exponent Elkies28.K28Z013.datum685.exponent Elkies28.K28Z013.datum686.exponent
    Elkies28.K28Z013.datum684.root Elkies28.K28Z013.datum685.root Elkies28.K28Z013.datum686.root
    61101 61102 61103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum684 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum684 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum684 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum685 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum685 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum685 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum686 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum686 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum686 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143812) =
      [(61101, 2), (61102, 2), (61103, 2)])

/-- Fully split scalar CSR row 143813, above 765143. -/
theorem row_143813 : ordinaryPi (FullData.A.row (143813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765143) := ⟨Elkies28.K28Z013.datum689.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143813 : Fin 149155) 765143
    Elkies28.K28Z013.datum689.translatedRoot Elkies28.K28Z013.datum690.translatedRoot Elkies28.K28Z013.datum691.translatedRoot
    Elkies28.K28Z013.datum689.exponent Elkies28.K28Z013.datum690.exponent Elkies28.K28Z013.datum691.exponent
    Elkies28.K28Z013.datum689.root Elkies28.K28Z013.datum690.root Elkies28.K28Z013.datum691.root
    61106 61107 61108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum689 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum689 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum689 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum690 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum690 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum690 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum691 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum691 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum691 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143813) =
      [(61106, 2), (61107, 2), (61108, 2)])

/-- Fully split scalar CSR row 143814, above 765307. -/
theorem row_143814 : ordinaryPi (FullData.A.row (143814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765307) := ⟨Elkies28.K28Z013.datum703.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143814 : Fin 149155) 765307
    Elkies28.K28Z013.datum703.translatedRoot Elkies28.K28Z013.datum704.translatedRoot Elkies28.K28Z013.datum705.translatedRoot
    Elkies28.K28Z013.datum703.exponent Elkies28.K28Z013.datum704.exponent Elkies28.K28Z013.datum705.exponent
    Elkies28.K28Z013.datum703.root Elkies28.K28Z013.datum704.root Elkies28.K28Z013.datum705.root
    61120 61121 61122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum703 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum703 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum703 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum704 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum704 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum704 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum705 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum705 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum705 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143814) =
      [(61120, 2), (61121, 2), (61122, 2)])

/-- Fully split scalar CSR row 143815, above 765313. -/
theorem row_143815 : ordinaryPi (FullData.A.row (143815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765313) := ⟨Elkies28.K28Z013.datum706.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143815 : Fin 149155) 765313
    Elkies28.K28Z013.datum706.translatedRoot Elkies28.K28Z013.datum707.translatedRoot Elkies28.K28Z013.datum708.translatedRoot
    Elkies28.K28Z013.datum706.exponent Elkies28.K28Z013.datum707.exponent Elkies28.K28Z013.datum708.exponent
    Elkies28.K28Z013.datum706.root Elkies28.K28Z013.datum707.root Elkies28.K28Z013.datum708.root
    61123 61124 61125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum706 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum706 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum706 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum707 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum707 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum707 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum708 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum708 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum708 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143815) =
      [(61123, 2), (61124, 2), (61125, 2)])

/-- Fully split scalar CSR row 143816, above 765487. -/
theorem row_143816 : ordinaryPi (FullData.A.row (143816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765487) := ⟨Elkies28.K28Z013.datum716.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143816 : Fin 149155) 765487
    Elkies28.K28Z013.datum716.translatedRoot Elkies28.K28Z013.datum717.translatedRoot Elkies28.K28Z013.datum718.translatedRoot
    Elkies28.K28Z013.datum716.exponent Elkies28.K28Z013.datum717.exponent Elkies28.K28Z013.datum718.exponent
    Elkies28.K28Z013.datum716.root Elkies28.K28Z013.datum717.root Elkies28.K28Z013.datum718.root
    61133 61134 61135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum716 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum716 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum716 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum717 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum717 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum717 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum718 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum718 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum718 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143816) =
      [(61133, 2), (61134, 2), (61135, 2)])

/-- Fully split scalar CSR row 143817, above 765851. -/
theorem row_143817 : ordinaryPi (FullData.A.row (143817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765851) := ⟨Elkies28.K28Z013.datum734.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143817 : Fin 149155) 765851
    Elkies28.K28Z013.datum734.translatedRoot Elkies28.K28Z013.datum735.translatedRoot Elkies28.K28Z013.datum736.translatedRoot
    Elkies28.K28Z013.datum734.exponent Elkies28.K28Z013.datum735.exponent Elkies28.K28Z013.datum736.exponent
    Elkies28.K28Z013.datum734.root Elkies28.K28Z013.datum735.root Elkies28.K28Z013.datum736.root
    61151 61152 61153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum734 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum734 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum734 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum735 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum735 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum735 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum736 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum736 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum736 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143817) =
      [(61151, 2), (61152, 2), (61153, 2)])

/-- Fully split scalar CSR row 143818, above 765859. -/
theorem row_143818 : ordinaryPi (FullData.A.row (143818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765859) := ⟨Elkies28.K28Z013.datum738.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143818 : Fin 149155) 765859
    Elkies28.K28Z013.datum738.translatedRoot Elkies28.K28Z013.datum739.translatedRoot Elkies28.K28Z013.datum740.translatedRoot
    Elkies28.K28Z013.datum738.exponent Elkies28.K28Z013.datum739.exponent Elkies28.K28Z013.datum740.exponent
    Elkies28.K28Z013.datum738.root Elkies28.K28Z013.datum739.root Elkies28.K28Z013.datum740.root
    61155 61156 61157
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum738 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum738 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum738 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum739 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum739 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum739 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum739 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum739 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum740 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum740 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum740 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61157, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143818) =
      [(61155, 2), (61156, 2), (61157, 2)])

/-- Fully split scalar CSR row 143819, above 765949. -/
theorem row_143819 : ordinaryPi (FullData.A.row (143819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 765949) := ⟨Elkies28.K28Z013.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143819 : Fin 149155) 765949
    Elkies28.K28Z013.datum746.translatedRoot Elkies28.K28Z013.datum747.translatedRoot Elkies28.K28Z013.datum748.translatedRoot
    Elkies28.K28Z013.datum746.exponent Elkies28.K28Z013.datum747.exponent Elkies28.K28Z013.datum748.exponent
    Elkies28.K28Z013.datum746.root Elkies28.K28Z013.datum747.root Elkies28.K28Z013.datum748.root
    61163 61164 61165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum746 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum746 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum746 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum747 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum747 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum747 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum748 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum748 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum748 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143819) =
      [(61163, 2), (61164, 2), (61165, 2)])

/-- Fully split scalar CSR row 143820, above 766021. -/
theorem row_143820 : ordinaryPi (FullData.A.row (143820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 766021) := ⟨Elkies28.K28Z013.datum751.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143820 : Fin 149155) 766021
    Elkies28.K28Z013.datum751.translatedRoot Elkies28.K28Z013.datum752.translatedRoot Elkies28.K28Z013.datum753.translatedRoot
    Elkies28.K28Z013.datum751.exponent Elkies28.K28Z013.datum752.exponent Elkies28.K28Z013.datum753.exponent
    Elkies28.K28Z013.datum751.root Elkies28.K28Z013.datum752.root Elkies28.K28Z013.datum753.root
    61168 61169 61170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum751 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum751 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum751 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum752 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum752 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum752 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum753 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum753 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum753 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143820) =
      [(61168, 2), (61169, 2), (61170, 2)])

/-- Fully split scalar CSR row 143821, above 766301. -/
theorem row_143821 : ordinaryPi (FullData.A.row (143821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 766301) := ⟨Elkies28.K28Z013.datum767.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143821 : Fin 149155) 766301
    Elkies28.K28Z013.datum767.translatedRoot Elkies28.K28Z013.datum768.translatedRoot Elkies28.K28Z013.datum769.translatedRoot
    Elkies28.K28Z013.datum767.exponent Elkies28.K28Z013.datum768.exponent Elkies28.K28Z013.datum769.exponent
    Elkies28.K28Z013.datum767.root Elkies28.K28Z013.datum768.root Elkies28.K28Z013.datum769.root
    61184 61185 61186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum767 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum767 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum767 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum768 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum768 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum768 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum769 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum769 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum769 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143821) =
      [(61184, 2), (61185, 2), (61186, 2)])

/-- Fully split scalar CSR row 143822, above 766373. -/
theorem row_143822 : ordinaryPi (FullData.A.row (143822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 766373) := ⟨Elkies28.K28Z013.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143822 : Fin 149155) 766373
    Elkies28.K28Z013.datum773.translatedRoot Elkies28.K28Z013.datum774.translatedRoot Elkies28.K28Z013.datum775.translatedRoot
    Elkies28.K28Z013.datum773.exponent Elkies28.K28Z013.datum774.exponent Elkies28.K28Z013.datum775.exponent
    Elkies28.K28Z013.datum773.root Elkies28.K28Z013.datum774.root Elkies28.K28Z013.datum775.root
    61190 61191 61192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum773 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum773 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum773 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum774 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum774 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum774 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum775 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum775 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum775 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143822) =
      [(61190, 2), (61191, 2), (61192, 2)])

/-- Fully split scalar CSR row 143823, above 766387. -/
theorem row_143823 : ordinaryPi (FullData.A.row (143823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 766387) := ⟨Elkies28.K28Z013.datum776.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143823 : Fin 149155) 766387
    Elkies28.K28Z013.datum776.translatedRoot Elkies28.K28Z013.datum777.translatedRoot Elkies28.K28Z013.datum778.translatedRoot
    Elkies28.K28Z013.datum776.exponent Elkies28.K28Z013.datum777.exponent Elkies28.K28Z013.datum778.exponent
    Elkies28.K28Z013.datum776.root Elkies28.K28Z013.datum777.root Elkies28.K28Z013.datum778.root
    61193 61194 61195
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum776 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum776 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum776 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum777 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum777 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum777 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum778 ∈ Elkies28.K28C305.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum778 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum778 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61195, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143823) =
      [(61193, 2), (61194, 2), (61195, 2)])

/-- Fully split scalar CSR row 143824, above 766679. -/
theorem row_143824 : ordinaryPi (FullData.A.row (143824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 766679) := ⟨Elkies28.K28Z013.datum790.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143824 : Fin 149155) 766679
    Elkies28.K28Z013.datum790.translatedRoot Elkies28.K28Z013.datum791.translatedRoot Elkies28.K28Z013.datum792.translatedRoot
    Elkies28.K28Z013.datum790.exponent Elkies28.K28Z013.datum791.exponent Elkies28.K28Z013.datum792.exponent
    Elkies28.K28Z013.datum790.root Elkies28.K28Z013.datum791.root Elkies28.K28Z013.datum792.root
    61207 61208 61209
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum790 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum790 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum790 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum791 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum791 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum791 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum792 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum792 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum792 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61209, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143824) =
      [(61207, 2), (61208, 2), (61209, 2)])

/-- Fully split scalar CSR row 143825, above 766721. -/
theorem row_143825 : ordinaryPi (FullData.A.row (143825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 766721) := ⟨Elkies28.K28Z013.datum793.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143825 : Fin 149155) 766721
    Elkies28.K28Z013.datum793.translatedRoot Elkies28.K28Z013.datum794.translatedRoot Elkies28.K28Z013.datum795.translatedRoot
    Elkies28.K28Z013.datum793.exponent Elkies28.K28Z013.datum794.exponent Elkies28.K28Z013.datum795.exponent
    Elkies28.K28Z013.datum793.root Elkies28.K28Z013.datum794.root Elkies28.K28Z013.datum795.root
    61210 61211 61212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum793 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum793 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum793 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum794 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum794 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum794 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum795 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum795 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum795 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143825) =
      [(61210, 2), (61211, 2), (61212, 2)])

/-- Fully split scalar CSR row 143826, above 766769. -/
theorem row_143826 : ordinaryPi (FullData.A.row (143826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 766769) := ⟨Elkies28.K28Z013.datum797.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143826 : Fin 149155) 766769
    Elkies28.K28Z013.datum797.translatedRoot Elkies28.K28Z013.datum798.translatedRoot Elkies28.K28Z013.datum799.translatedRoot
    Elkies28.K28Z013.datum797.exponent Elkies28.K28Z013.datum798.exponent Elkies28.K28Z013.datum799.exponent
    Elkies28.K28Z013.datum797.root Elkies28.K28Z013.datum798.root Elkies28.K28Z013.datum799.root
    61214 61215 61216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum797 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum797 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum797 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum798 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum798 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum798 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum799 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum799 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum799 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143826) =
      [(61214, 2), (61215, 2), (61216, 2)])

/-- Fully split scalar CSR row 143827, above 766861. -/
theorem row_143827 : ordinaryPi (FullData.A.row (143827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 766861) := ⟨Elkies28.K28Z013.datum802.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143827 : Fin 149155) 766861
    Elkies28.K28Z013.datum802.translatedRoot Elkies28.K28Z013.datum803.translatedRoot Elkies28.K28Z013.datum804.translatedRoot
    Elkies28.K28Z013.datum802.exponent Elkies28.K28Z013.datum803.exponent Elkies28.K28Z013.datum804.exponent
    Elkies28.K28Z013.datum802.root Elkies28.K28Z013.datum803.root Elkies28.K28Z013.datum804.root
    61219 61220 61221
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum802 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum802 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum802 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum803 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum803 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum803 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum804 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum804 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum804 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61221, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143827) =
      [(61219, 2), (61220, 2), (61221, 2)])

/-- Fully split scalar CSR row 143828, above 766873. -/
theorem row_143828 : ordinaryPi (FullData.A.row (143828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 766873) := ⟨Elkies28.K28Z013.datum806.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143828 : Fin 149155) 766873
    Elkies28.K28Z013.datum806.translatedRoot Elkies28.K28Z013.datum807.translatedRoot Elkies28.K28Z013.datum808.translatedRoot
    Elkies28.K28Z013.datum806.exponent Elkies28.K28Z013.datum807.exponent Elkies28.K28Z013.datum808.exponent
    Elkies28.K28Z013.datum806.root Elkies28.K28Z013.datum807.root Elkies28.K28Z013.datum808.root
    61223 61224 61225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum806 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum806 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum806 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum807 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum807 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum807 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum808 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum808 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum808 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143828) =
      [(61223, 2), (61224, 2), (61225, 2)])

/-- Fully split scalar CSR row 143829, above 767017. -/
theorem row_143829 : ordinaryPi (FullData.A.row (143829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767017) := ⟨Elkies28.K28Z013.datum813.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143829 : Fin 149155) 767017
    Elkies28.K28Z013.datum813.translatedRoot Elkies28.K28Z013.datum814.translatedRoot Elkies28.K28Z013.datum815.translatedRoot
    Elkies28.K28Z013.datum813.exponent Elkies28.K28Z013.datum814.exponent Elkies28.K28Z013.datum815.exponent
    Elkies28.K28Z013.datum813.root Elkies28.K28Z013.datum814.root Elkies28.K28Z013.datum815.root
    61230 61231 61232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum813 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum813 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum813 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum814 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum814 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum814 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum815 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum815 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum815 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143829) =
      [(61230, 2), (61231, 2), (61232, 2)])

/-- Fully split scalar CSR row 143830, above 767051. -/
theorem row_143830 : ordinaryPi (FullData.A.row (143830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767051) := ⟨Elkies28.K28Z013.datum816.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143830 : Fin 149155) 767051
    Elkies28.K28Z013.datum816.translatedRoot Elkies28.K28Z013.datum817.translatedRoot Elkies28.K28Z013.datum818.translatedRoot
    Elkies28.K28Z013.datum816.exponent Elkies28.K28Z013.datum817.exponent Elkies28.K28Z013.datum818.exponent
    Elkies28.K28Z013.datum816.root Elkies28.K28Z013.datum817.root Elkies28.K28Z013.datum818.root
    61233 61234 61235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum816 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum816 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum816 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum817 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum817 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum817 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum818 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum818 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum818 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143830) =
      [(61233, 2), (61234, 2), (61235, 2)])

/-- Fully split scalar CSR row 143831, above 767093. -/
theorem row_143831 : ordinaryPi (FullData.A.row (143831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767093) := ⟨Elkies28.K28Z013.datum821.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143831 : Fin 149155) 767093
    Elkies28.K28Z013.datum821.translatedRoot Elkies28.K28Z013.datum822.translatedRoot Elkies28.K28Z013.datum823.translatedRoot
    Elkies28.K28Z013.datum821.exponent Elkies28.K28Z013.datum822.exponent Elkies28.K28Z013.datum823.exponent
    Elkies28.K28Z013.datum821.root Elkies28.K28Z013.datum822.root Elkies28.K28Z013.datum823.root
    61238 61239 61240
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum821 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum821 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum821 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum822 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum822 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum822 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum823 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum823 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum823 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61240, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143831) =
      [(61238, 2), (61239, 2), (61240, 2)])

/-- Fully split scalar CSR row 143832, above 767161. -/
theorem row_143832 : ordinaryPi (FullData.A.row (143832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767161) := ⟨Elkies28.K28Z013.datum828.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143832 : Fin 149155) 767161
    Elkies28.K28Z013.datum828.translatedRoot Elkies28.K28Z013.datum829.translatedRoot Elkies28.K28Z013.datum830.translatedRoot
    Elkies28.K28Z013.datum828.exponent Elkies28.K28Z013.datum829.exponent Elkies28.K28Z013.datum830.exponent
    Elkies28.K28Z013.datum828.root Elkies28.K28Z013.datum829.root Elkies28.K28Z013.datum830.root
    61245 61246 61247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum828 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum828 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum828 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum829 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum829 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum829 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum830 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum830 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum830 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143832) =
      [(61245, 2), (61246, 2), (61247, 2)])

/-- Fully split scalar CSR row 143833, above 767357. -/
theorem row_143833 : ordinaryPi (FullData.A.row (143833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767357) := ⟨Elkies28.K28Z013.datum839.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143833 : Fin 149155) 767357
    Elkies28.K28Z013.datum839.translatedRoot Elkies28.K28Z013.datum840.translatedRoot Elkies28.K28Z013.datum841.translatedRoot
    Elkies28.K28Z013.datum839.exponent Elkies28.K28Z013.datum840.exponent Elkies28.K28Z013.datum841.exponent
    Elkies28.K28Z013.datum839.root Elkies28.K28Z013.datum840.root Elkies28.K28Z013.datum841.root
    61256 61257 61258
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum839 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum839 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum839 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum840 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum840 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum840 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum841 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum841 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum841 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61258, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143833) =
      [(61256, 2), (61257, 2), (61258, 2)])

/-- Fully split scalar CSR row 143834, above 767399. -/
theorem row_143834 : ordinaryPi (FullData.A.row (143834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767399) := ⟨Elkies28.K28Z013.datum844.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143834 : Fin 149155) 767399
    Elkies28.K28Z013.datum844.translatedRoot Elkies28.K28Z013.datum845.translatedRoot Elkies28.K28Z013.datum846.translatedRoot
    Elkies28.K28Z013.datum844.exponent Elkies28.K28Z013.datum845.exponent Elkies28.K28Z013.datum846.exponent
    Elkies28.K28Z013.datum844.root Elkies28.K28Z013.datum845.root Elkies28.K28Z013.datum846.root
    61261 61262 61263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum844 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum844 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum844 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum845 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum845 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum845 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum846 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum846 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum846 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143834) =
      [(61261, 2), (61262, 2), (61263, 2)])

/-- Fully split scalar CSR row 143835, above 767423. -/
theorem row_143835 : ordinaryPi (FullData.A.row (143835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767423) := ⟨Elkies28.K28Z013.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143835 : Fin 149155) 767423
    Elkies28.K28Z013.datum847.translatedRoot Elkies28.K28Z013.datum848.translatedRoot Elkies28.K28Z013.datum849.translatedRoot
    Elkies28.K28Z013.datum847.exponent Elkies28.K28Z013.datum848.exponent Elkies28.K28Z013.datum849.exponent
    Elkies28.K28Z013.datum847.root Elkies28.K28Z013.datum848.root Elkies28.K28Z013.datum849.root
    61264 61265 61266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum847 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum847 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum847 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum848 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum848 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum848 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum849 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum849 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum849 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143835) =
      [(61264, 2), (61265, 2), (61266, 2)])

/-- Fully split scalar CSR row 143836, above 767471. -/
theorem row_143836 : ordinaryPi (FullData.A.row (143836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767471) := ⟨Elkies28.K28Z013.datum850.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143836 : Fin 149155) 767471
    Elkies28.K28Z013.datum850.translatedRoot Elkies28.K28Z013.datum851.translatedRoot Elkies28.K28Z013.datum852.translatedRoot
    Elkies28.K28Z013.datum850.exponent Elkies28.K28Z013.datum851.exponent Elkies28.K28Z013.datum852.exponent
    Elkies28.K28Z013.datum850.root Elkies28.K28Z013.datum851.root Elkies28.K28Z013.datum852.root
    61267 61268 61269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum850 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum850 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum850 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum851 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum851 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum851 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum852 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum852 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum852 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143836) =
      [(61267, 2), (61268, 2), (61269, 2)])

/-- Fully split scalar CSR row 143837, above 767489. -/
theorem row_143837 : ordinaryPi (FullData.A.row (143837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767489) := ⟨Elkies28.K28Z013.datum853.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143837 : Fin 149155) 767489
    Elkies28.K28Z013.datum853.translatedRoot Elkies28.K28Z013.datum854.translatedRoot Elkies28.K28Z013.datum855.translatedRoot
    Elkies28.K28Z013.datum853.exponent Elkies28.K28Z013.datum854.exponent Elkies28.K28Z013.datum855.exponent
    Elkies28.K28Z013.datum853.root Elkies28.K28Z013.datum854.root Elkies28.K28Z013.datum855.root
    61270 61271 61272
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum853 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum853 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum853 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum854 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum854 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum854 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum855 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum855 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum855 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61272, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143837) =
      [(61270, 2), (61271, 2), (61272, 2)])

/-- Fully split scalar CSR row 143838, above 767513. -/
theorem row_143838 : ordinaryPi (FullData.A.row (143838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767513) := ⟨Elkies28.K28Z013.datum857.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143838 : Fin 149155) 767513
    Elkies28.K28Z013.datum857.translatedRoot Elkies28.K28Z013.datum858.translatedRoot Elkies28.K28Z013.datum859.translatedRoot
    Elkies28.K28Z013.datum857.exponent Elkies28.K28Z013.datum858.exponent Elkies28.K28Z013.datum859.exponent
    Elkies28.K28Z013.datum857.root Elkies28.K28Z013.datum858.root Elkies28.K28Z013.datum859.root
    61274 61275 61276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum857 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum857 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum857 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum858 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum858 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum858 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum859 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum859 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum859 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143838) =
      [(61274, 2), (61275, 2), (61276, 2)])

/-- Fully split scalar CSR row 143839, above 767527. -/
theorem row_143839 : ordinaryPi (FullData.A.row (143839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767527) := ⟨Elkies28.K28Z013.datum861.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143839 : Fin 149155) 767527
    Elkies28.K28Z013.datum861.translatedRoot Elkies28.K28Z013.datum862.translatedRoot Elkies28.K28Z013.datum863.translatedRoot
    Elkies28.K28Z013.datum861.exponent Elkies28.K28Z013.datum862.exponent Elkies28.K28Z013.datum863.exponent
    Elkies28.K28Z013.datum861.root Elkies28.K28Z013.datum862.root Elkies28.K28Z013.datum863.root
    61278 61279 61280
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum861 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum861 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum861 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum862 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum862 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum862 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum863 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum863 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum863 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61280, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143839) =
      [(61278, 2), (61279, 2), (61280, 2)])

/-- Fully split scalar CSR row 143840, above 767587. -/
theorem row_143840 : ordinaryPi (FullData.A.row (143840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767587) := ⟨Elkies28.K28Z013.datum866.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143840 : Fin 149155) 767587
    Elkies28.K28Z013.datum866.translatedRoot Elkies28.K28Z013.datum867.translatedRoot Elkies28.K28Z013.datum868.translatedRoot
    Elkies28.K28Z013.datum866.exponent Elkies28.K28Z013.datum867.exponent Elkies28.K28Z013.datum868.exponent
    Elkies28.K28Z013.datum866.root Elkies28.K28Z013.datum867.root Elkies28.K28Z013.datum868.root
    61283 61284 61285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum866 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum866 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum866 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum867 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum867 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum867 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum868 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum868 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum868 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143840) =
      [(61283, 2), (61284, 2), (61285, 2)])

/-- Fully split scalar CSR row 143841, above 767603. -/
theorem row_143841 : ordinaryPi (FullData.A.row (143841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767603) := ⟨Elkies28.K28Z013.datum870.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143841 : Fin 149155) 767603
    Elkies28.K28Z013.datum870.translatedRoot Elkies28.K28Z013.datum871.translatedRoot Elkies28.K28Z013.datum872.translatedRoot
    Elkies28.K28Z013.datum870.exponent Elkies28.K28Z013.datum871.exponent Elkies28.K28Z013.datum872.exponent
    Elkies28.K28Z013.datum870.root Elkies28.K28Z013.datum871.root Elkies28.K28Z013.datum872.root
    61287 61288 61289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum870 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum870 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum870 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum871 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum871 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum871 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum872 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum872 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum872 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143841) =
      [(61287, 2), (61288, 2), (61289, 2)])

/-- Fully split scalar CSR row 143842, above 767707. -/
theorem row_143842 : ordinaryPi (FullData.A.row (143842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767707) := ⟨Elkies28.K28Z013.datum877.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143842 : Fin 149155) 767707
    Elkies28.K28Z013.datum877.translatedRoot Elkies28.K28Z013.datum878.translatedRoot Elkies28.K28Z013.datum879.translatedRoot
    Elkies28.K28Z013.datum877.exponent Elkies28.K28Z013.datum878.exponent Elkies28.K28Z013.datum879.exponent
    Elkies28.K28Z013.datum877.root Elkies28.K28Z013.datum878.root Elkies28.K28Z013.datum879.root
    61294 61295 61296
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum877 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum877 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum877 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum878 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum878 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum878 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum879 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum879 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum879 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61296, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143842) =
      [(61294, 2), (61295, 2), (61296, 2)])

/-- Fully split scalar CSR row 143843, above 767831. -/
theorem row_143843 : ordinaryPi (FullData.A.row (143843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 767831) := ⟨Elkies28.K28Z013.datum883.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143843 : Fin 149155) 767831
    Elkies28.K28Z013.datum883.translatedRoot Elkies28.K28Z013.datum884.translatedRoot Elkies28.K28Z013.datum885.translatedRoot
    Elkies28.K28Z013.datum883.exponent Elkies28.K28Z013.datum884.exponent Elkies28.K28Z013.datum885.exponent
    Elkies28.K28Z013.datum883.root Elkies28.K28Z013.datum884.root Elkies28.K28Z013.datum885.root
    61300 61301 61302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum883 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum883 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum883 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum884 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum884 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum884 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum885 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum885 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum885 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143843) =
      [(61300, 2), (61301, 2), (61302, 2)])

/-- Fully split scalar CSR row 143844, above 768101. -/
theorem row_143844 : ordinaryPi (FullData.A.row (143844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 768101) := ⟨Elkies28.K28Z013.datum895.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143844 : Fin 149155) 768101
    Elkies28.K28Z013.datum895.translatedRoot Elkies28.K28Z013.datum896.translatedRoot Elkies28.K28Z013.datum897.translatedRoot
    Elkies28.K28Z013.datum895.exponent Elkies28.K28Z013.datum896.exponent Elkies28.K28Z013.datum897.exponent
    Elkies28.K28Z013.datum895.root Elkies28.K28Z013.datum896.root Elkies28.K28Z013.datum897.root
    61312 61313 61314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum895 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum895 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum895 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum896 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum896 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum896 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum897 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum897 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum897 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143844) =
      [(61312, 2), (61313, 2), (61314, 2)])

/-- Fully split scalar CSR row 143845, above 768167. -/
theorem row_143845 : ordinaryPi (FullData.A.row (143845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 768167) := ⟨Elkies28.K28Z013.datum899.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143845 : Fin 149155) 768167
    Elkies28.K28Z013.datum899.translatedRoot Elkies28.K28Z013.datum900.translatedRoot Elkies28.K28Z013.datum901.translatedRoot
    Elkies28.K28Z013.datum899.exponent Elkies28.K28Z013.datum900.exponent Elkies28.K28Z013.datum901.exponent
    Elkies28.K28Z013.datum899.root Elkies28.K28Z013.datum900.root Elkies28.K28Z013.datum901.root
    61316 61317 61318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum899 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum899 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum899 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum900 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum900 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum900 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum901 ∈ Elkies28.K28C306.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum901 ∈ Elkies28.K28T00N038.rawData := by
        rw [Elkies28.K28T00N038.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum901 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨61318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143845) =
      [(61316, 2), (61317, 2), (61318, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
