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
/-- Fully split scalar CSR row 146946, above 1016339. -/
theorem row_146946 : ordinaryPi (FullData.A.row (146946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016339) := ⟨Elkies28.K28Z032.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146946 : Fin 149155) 1016339
    Elkies28.K28Z032.datum208.translatedRoot Elkies28.K28Z032.datum209.translatedRoot Elkies28.K28Z032.datum210.translatedRoot
    Elkies28.K28Z032.datum208.exponent Elkies28.K28Z032.datum209.exponent Elkies28.K28Z032.datum210.exponent
    Elkies28.K28Z032.datum208.root Elkies28.K28Z032.datum209.root Elkies28.K28Z032.datum210.root
    79625 79626 79627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum208 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum208 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum208 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum209 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum209 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum209 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum210 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum210 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum210 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146946) =
      [(79625, 2), (79626, 2), (79627, 2)])

/-- Fully split scalar CSR row 146947, above 1016401. -/
theorem row_146947 : ordinaryPi (FullData.A.row (146947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016401) := ⟨Elkies28.K28Z032.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146947 : Fin 149155) 1016401
    Elkies28.K28Z032.datum216.translatedRoot Elkies28.K28Z032.datum217.translatedRoot Elkies28.K28Z032.datum218.translatedRoot
    Elkies28.K28Z032.datum216.exponent Elkies28.K28Z032.datum217.exponent Elkies28.K28Z032.datum218.exponent
    Elkies28.K28Z032.datum216.root Elkies28.K28Z032.datum217.root Elkies28.K28Z032.datum218.root
    79633 79634 79635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum216 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum216 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum216 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum217 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum217 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum217 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum218 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum218 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum218 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146947) =
      [(79633, 2), (79634, 2), (79635, 2)])

/-- Fully split scalar CSR row 146948, above 1016527. -/
theorem row_146948 : ordinaryPi (FullData.A.row (146948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016527) := ⟨Elkies28.K28Z032.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146948 : Fin 149155) 1016527
    Elkies28.K28Z032.datum220.translatedRoot Elkies28.K28Z032.datum221.translatedRoot Elkies28.K28Z032.datum222.translatedRoot
    Elkies28.K28Z032.datum220.exponent Elkies28.K28Z032.datum221.exponent Elkies28.K28Z032.datum222.exponent
    Elkies28.K28Z032.datum220.root Elkies28.K28Z032.datum221.root Elkies28.K28Z032.datum222.root
    79637 79638 79639
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum220 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum220 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum220 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum221 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum221 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum221 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum222 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum222 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum222 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79639, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146948) =
      [(79637, 2), (79638, 2), (79639, 2)])

/-- Fully split scalar CSR row 146949, above 1016611. -/
theorem row_146949 : ordinaryPi (FullData.A.row (146949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016611) := ⟨Elkies28.K28Z032.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146949 : Fin 149155) 1016611
    Elkies28.K28Z032.datum227.translatedRoot Elkies28.K28Z032.datum228.translatedRoot Elkies28.K28Z032.datum229.translatedRoot
    Elkies28.K28Z032.datum227.exponent Elkies28.K28Z032.datum228.exponent Elkies28.K28Z032.datum229.exponent
    Elkies28.K28Z032.datum227.root Elkies28.K28Z032.datum228.root Elkies28.K28Z032.datum229.root
    79644 79645 79646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum227 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum227 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum227 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum228 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum228 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum228 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum229 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum229 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum229 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146949) =
      [(79644, 2), (79645, 2), (79646, 2)])

/-- Fully split scalar CSR row 146950, above 1016689. -/
theorem row_146950 : ordinaryPi (FullData.A.row (146950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016689) := ⟨Elkies28.K28Z032.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146950 : Fin 149155) 1016689
    Elkies28.K28Z032.datum233.translatedRoot Elkies28.K28Z032.datum234.translatedRoot Elkies28.K28Z032.datum235.translatedRoot
    Elkies28.K28Z032.datum233.exponent Elkies28.K28Z032.datum234.exponent Elkies28.K28Z032.datum235.exponent
    Elkies28.K28Z032.datum233.root Elkies28.K28Z032.datum234.root Elkies28.K28Z032.datum235.root
    79650 79651 79652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum233 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum233 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum233 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum234 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum234 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum234 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum235 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum235 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum235 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146950) =
      [(79650, 2), (79651, 2), (79652, 2)])

/-- Fully split scalar CSR row 146951, above 1016749. -/
theorem row_146951 : ordinaryPi (FullData.A.row (146951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016749) := ⟨Elkies28.K28Z032.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146951 : Fin 149155) 1016749
    Elkies28.K28Z032.datum237.translatedRoot Elkies28.K28Z032.datum238.translatedRoot Elkies28.K28Z032.datum239.translatedRoot
    Elkies28.K28Z032.datum237.exponent Elkies28.K28Z032.datum238.exponent Elkies28.K28Z032.datum239.exponent
    Elkies28.K28Z032.datum237.root Elkies28.K28Z032.datum238.root Elkies28.K28Z032.datum239.root
    79654 79655 79656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum237 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum237 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum237 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum238 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum238 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum238 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum239 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum239 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum239 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146951) =
      [(79654, 2), (79655, 2), (79656, 2)])

/-- Fully split scalar CSR row 146952, above 1016839. -/
theorem row_146952 : ordinaryPi (FullData.A.row (146952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016839) := ⟨Elkies28.K28Z032.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146952 : Fin 149155) 1016839
    Elkies28.K28Z032.datum241.translatedRoot Elkies28.K28Z032.datum242.translatedRoot Elkies28.K28Z032.datum243.translatedRoot
    Elkies28.K28Z032.datum241.exponent Elkies28.K28Z032.datum242.exponent Elkies28.K28Z032.datum243.exponent
    Elkies28.K28Z032.datum241.root Elkies28.K28Z032.datum242.root Elkies28.K28Z032.datum243.root
    79658 79659 79660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum241 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum241 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum241 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum242 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum242 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum242 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum243 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum243 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum243 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146952) =
      [(79658, 2), (79659, 2), (79660, 2)])

/-- Fully split scalar CSR row 146953, above 1016881. -/
theorem row_146953 : ordinaryPi (FullData.A.row (146953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016881) := ⟨Elkies28.K28Z032.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146953 : Fin 149155) 1016881
    Elkies28.K28Z032.datum247.translatedRoot Elkies28.K28Z032.datum248.translatedRoot Elkies28.K28Z032.datum249.translatedRoot
    Elkies28.K28Z032.datum247.exponent Elkies28.K28Z032.datum248.exponent Elkies28.K28Z032.datum249.exponent
    Elkies28.K28Z032.datum247.root Elkies28.K28Z032.datum248.root Elkies28.K28Z032.datum249.root
    79664 79665 79666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum247 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum247 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum247 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum248 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum248 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum248 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum249 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum249 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum249 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146953) =
      [(79664, 2), (79665, 2), (79666, 2)])

/-- Fully split scalar CSR row 146954, above 1016929. -/
theorem row_146954 : ordinaryPi (FullData.A.row (146954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016929) := ⟨Elkies28.K28Z032.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146954 : Fin 149155) 1016929
    Elkies28.K28Z032.datum251.translatedRoot Elkies28.K28Z032.datum252.translatedRoot Elkies28.K28Z032.datum253.translatedRoot
    Elkies28.K28Z032.datum251.exponent Elkies28.K28Z032.datum252.exponent Elkies28.K28Z032.datum253.exponent
    Elkies28.K28Z032.datum251.root Elkies28.K28Z032.datum252.root Elkies28.K28Z032.datum253.root
    79668 79669 79670
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum251 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum251 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum251 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum252 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum252 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum252 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum253 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum253 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum253 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79670, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146954) =
      [(79668, 2), (79669, 2), (79670, 2)])

/-- Fully split scalar CSR row 146955, above 1016971. -/
theorem row_146955 : ordinaryPi (FullData.A.row (146955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016971) := ⟨Elkies28.K28Z032.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146955 : Fin 149155) 1016971
    Elkies28.K28Z032.datum254.translatedRoot Elkies28.K28Z032.datum255.translatedRoot Elkies28.K28Z032.datum256.translatedRoot
    Elkies28.K28Z032.datum254.exponent Elkies28.K28Z032.datum255.exponent Elkies28.K28Z032.datum256.exponent
    Elkies28.K28Z032.datum254.root Elkies28.K28Z032.datum255.root Elkies28.K28Z032.datum256.root
    79671 79672 79673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum254 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum254 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum254 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum255 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum255 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum255 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum256 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum256 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum256 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146955) =
      [(79671, 2), (79672, 2), (79673, 2)])

/-- Fully split scalar CSR row 146956, above 1017077. -/
theorem row_146956 : ordinaryPi (FullData.A.row (146956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1017077) := ⟨Elkies28.K28Z032.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146956 : Fin 149155) 1017077
    Elkies28.K28Z032.datum260.translatedRoot Elkies28.K28Z032.datum261.translatedRoot Elkies28.K28Z032.datum262.translatedRoot
    Elkies28.K28Z032.datum260.exponent Elkies28.K28Z032.datum261.exponent Elkies28.K28Z032.datum262.exponent
    Elkies28.K28Z032.datum260.root Elkies28.K28Z032.datum261.root Elkies28.K28Z032.datum262.root
    79677 79678 79679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum260 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum260 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum260 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum261 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum261 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum261 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum262 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum262 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum262 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146956) =
      [(79677, 2), (79678, 2), (79679, 2)])

/-- Fully split scalar CSR row 146957, above 1017209. -/
theorem row_146957 : ordinaryPi (FullData.A.row (146957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1017209) := ⟨Elkies28.K28Z032.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146957 : Fin 149155) 1017209
    Elkies28.K28Z032.datum267.translatedRoot Elkies28.K28Z032.datum268.translatedRoot Elkies28.K28Z032.datum269.translatedRoot
    Elkies28.K28Z032.datum267.exponent Elkies28.K28Z032.datum268.exponent Elkies28.K28Z032.datum269.exponent
    Elkies28.K28Z032.datum267.root Elkies28.K28Z032.datum268.root Elkies28.K28Z032.datum269.root
    79684 79685 79686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum267 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum267 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum267 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum268 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum268 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum268 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum269 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum269 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum269 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146957) =
      [(79684, 2), (79685, 2), (79686, 2)])

/-- Fully split scalar CSR row 146958, above 1017311. -/
theorem row_146958 : ordinaryPi (FullData.A.row (146958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1017311) := ⟨Elkies28.K28Z032.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146958 : Fin 149155) 1017311
    Elkies28.K28Z032.datum274.translatedRoot Elkies28.K28Z032.datum275.translatedRoot Elkies28.K28Z032.datum276.translatedRoot
    Elkies28.K28Z032.datum274.exponent Elkies28.K28Z032.datum275.exponent Elkies28.K28Z032.datum276.exponent
    Elkies28.K28Z032.datum274.root Elkies28.K28Z032.datum275.root Elkies28.K28Z032.datum276.root
    79691 79692 79693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum274 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum274 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum274 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum275 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum275 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum275 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum276 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum276 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum276 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146958) =
      [(79691, 2), (79692, 2), (79693, 2)])

/-- Fully split scalar CSR row 146959, above 1017353. -/
theorem row_146959 : ordinaryPi (FullData.A.row (146959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1017353) := ⟨Elkies28.K28Z032.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146959 : Fin 149155) 1017353
    Elkies28.K28Z032.datum279.translatedRoot Elkies28.K28Z032.datum280.translatedRoot Elkies28.K28Z032.datum281.translatedRoot
    Elkies28.K28Z032.datum279.exponent Elkies28.K28Z032.datum280.exponent Elkies28.K28Z032.datum281.exponent
    Elkies28.K28Z032.datum279.root Elkies28.K28Z032.datum280.root Elkies28.K28Z032.datum281.root
    79696 79697 79698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum279 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum279 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum279 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum280 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum280 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum280 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum281 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum281 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum281 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146959) =
      [(79696, 2), (79697, 2), (79698, 2)])

/-- Fully split scalar CSR row 146960, above 1017607. -/
theorem row_146960 : ordinaryPi (FullData.A.row (146960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1017607) := ⟨Elkies28.K28Z032.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146960 : Fin 149155) 1017607
    Elkies28.K28Z032.datum292.translatedRoot Elkies28.K28Z032.datum293.translatedRoot Elkies28.K28Z032.datum294.translatedRoot
    Elkies28.K28Z032.datum292.exponent Elkies28.K28Z032.datum293.exponent Elkies28.K28Z032.datum294.exponent
    Elkies28.K28Z032.datum292.root Elkies28.K28Z032.datum293.root Elkies28.K28Z032.datum294.root
    79709 79710 79711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum292 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum292 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum292 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum293 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum293 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum293 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum294 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum294 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum294 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146960) =
      [(79709, 2), (79710, 2), (79711, 2)])

/-- Fully split scalar CSR row 146961, above 1017719. -/
theorem row_146961 : ordinaryPi (FullData.A.row (146961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1017719) := ⟨Elkies28.K28Z032.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146961 : Fin 149155) 1017719
    Elkies28.K28Z032.datum298.translatedRoot Elkies28.K28Z032.datum299.translatedRoot Elkies28.K28Z032.datum300.translatedRoot
    Elkies28.K28Z032.datum298.exponent Elkies28.K28Z032.datum299.exponent Elkies28.K28Z032.datum300.exponent
    Elkies28.K28Z032.datum298.root Elkies28.K28Z032.datum299.root Elkies28.K28Z032.datum300.root
    79715 79716 79717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum298 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum298 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum298 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum299 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum299 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum299 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum300 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum300 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum300 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146961) =
      [(79715, 2), (79716, 2), (79717, 2)])

/-- Fully split scalar CSR row 146962, above 1017721. -/
theorem row_146962 : ordinaryPi (FullData.A.row (146962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1017721) := ⟨Elkies28.K28Z032.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146962 : Fin 149155) 1017721
    Elkies28.K28Z032.datum301.translatedRoot Elkies28.K28Z032.datum302.translatedRoot Elkies28.K28Z032.datum303.translatedRoot
    Elkies28.K28Z032.datum301.exponent Elkies28.K28Z032.datum302.exponent Elkies28.K28Z032.datum303.exponent
    Elkies28.K28Z032.datum301.root Elkies28.K28Z032.datum302.root Elkies28.K28Z032.datum303.root
    79718 79719 79720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum301 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum301 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum301 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum302 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum302 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum302 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum303 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum303 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum303 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146962) =
      [(79718, 2), (79719, 2), (79720, 2)])

/-- Fully split scalar CSR row 146963, above 1017787. -/
theorem row_146963 : ordinaryPi (FullData.A.row (146963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1017787) := ⟨Elkies28.K28Z032.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146963 : Fin 149155) 1017787
    Elkies28.K28Z032.datum306.translatedRoot Elkies28.K28Z032.datum307.translatedRoot Elkies28.K28Z032.datum308.translatedRoot
    Elkies28.K28Z032.datum306.exponent Elkies28.K28Z032.datum307.exponent Elkies28.K28Z032.datum308.exponent
    Elkies28.K28Z032.datum306.root Elkies28.K28Z032.datum307.root Elkies28.K28Z032.datum308.root
    79723 79724 79725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum306 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum306 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum306 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum307 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum307 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum307 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum308 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum308 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum308 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146963) =
      [(79723, 2), (79724, 2), (79725, 2)])

/-- Fully split scalar CSR row 146964, above 1017827. -/
theorem row_146964 : ordinaryPi (FullData.A.row (146964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1017827) := ⟨Elkies28.K28Z032.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146964 : Fin 149155) 1017827
    Elkies28.K28Z032.datum310.translatedRoot Elkies28.K28Z032.datum311.translatedRoot Elkies28.K28Z032.datum312.translatedRoot
    Elkies28.K28Z032.datum310.exponent Elkies28.K28Z032.datum311.exponent Elkies28.K28Z032.datum312.exponent
    Elkies28.K28Z032.datum310.root Elkies28.K28Z032.datum311.root Elkies28.K28Z032.datum312.root
    79727 79728 79729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum310 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum310 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum310 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum311 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum311 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum311 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum312 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum312 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum312 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146964) =
      [(79727, 2), (79728, 2), (79729, 2)])

/-- Fully split scalar CSR row 146965, above 1017953. -/
theorem row_146965 : ordinaryPi (FullData.A.row (146965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1017953) := ⟨Elkies28.K28Z032.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146965 : Fin 149155) 1017953
    Elkies28.K28Z032.datum318.translatedRoot Elkies28.K28Z032.datum319.translatedRoot Elkies28.K28Z032.datum320.translatedRoot
    Elkies28.K28Z032.datum318.exponent Elkies28.K28Z032.datum319.exponent Elkies28.K28Z032.datum320.exponent
    Elkies28.K28Z032.datum318.root Elkies28.K28Z032.datum319.root Elkies28.K28Z032.datum320.root
    79735 79736 79737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum318 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum318 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum318 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum319 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum319 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum319 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum320 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum320 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum320 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146965) =
      [(79735, 2), (79736, 2), (79737, 2)])

/-- Fully split scalar CSR row 146966, above 1018123. -/
theorem row_146966 : ordinaryPi (FullData.A.row (146966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1018123) := ⟨Elkies28.K28Z032.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146966 : Fin 149155) 1018123
    Elkies28.K28Z032.datum326.translatedRoot Elkies28.K28Z032.datum327.translatedRoot Elkies28.K28Z032.datum328.translatedRoot
    Elkies28.K28Z032.datum326.exponent Elkies28.K28Z032.datum327.exponent Elkies28.K28Z032.datum328.exponent
    Elkies28.K28Z032.datum326.root Elkies28.K28Z032.datum327.root Elkies28.K28Z032.datum328.root
    79743 79744 79745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum326 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum326 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum326 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum327 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum327 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum327 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum328 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum328 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum328 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146966) =
      [(79743, 2), (79744, 2), (79745, 2)])

/-- Fully split scalar CSR row 146967, above 1018301. -/
theorem row_146967 : ordinaryPi (FullData.A.row (146967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1018301) := ⟨Elkies28.K28Z032.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146967 : Fin 149155) 1018301
    Elkies28.K28Z032.datum331.translatedRoot Elkies28.K28Z032.datum332.translatedRoot Elkies28.K28Z032.datum333.translatedRoot
    Elkies28.K28Z032.datum331.exponent Elkies28.K28Z032.datum332.exponent Elkies28.K28Z032.datum333.exponent
    Elkies28.K28Z032.datum331.root Elkies28.K28Z032.datum332.root Elkies28.K28Z032.datum333.root
    79748 79749 79750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum331 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum331 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum331 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum332 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum332 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum332 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum333 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum333 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum333 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146967) =
      [(79748, 2), (79749, 2), (79750, 2)])

/-- Fully split scalar CSR row 146968, above 1018439. -/
theorem row_146968 : ordinaryPi (FullData.A.row (146968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1018439) := ⟨Elkies28.K28Z032.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146968 : Fin 149155) 1018439
    Elkies28.K28Z032.datum337.translatedRoot Elkies28.K28Z032.datum338.translatedRoot Elkies28.K28Z032.datum339.translatedRoot
    Elkies28.K28Z032.datum337.exponent Elkies28.K28Z032.datum338.exponent Elkies28.K28Z032.datum339.exponent
    Elkies28.K28Z032.datum337.root Elkies28.K28Z032.datum338.root Elkies28.K28Z032.datum339.root
    79754 79755 79756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum337 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum337 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum337 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum338 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum338 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum338 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum339 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum339 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum339 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146968) =
      [(79754, 2), (79755, 2), (79756, 2)])

/-- Fully split scalar CSR row 146969, above 1018447. -/
theorem row_146969 : ordinaryPi (FullData.A.row (146969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1018447) := ⟨Elkies28.K28Z032.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146969 : Fin 149155) 1018447
    Elkies28.K28Z032.datum340.translatedRoot Elkies28.K28Z032.datum341.translatedRoot Elkies28.K28Z032.datum342.translatedRoot
    Elkies28.K28Z032.datum340.exponent Elkies28.K28Z032.datum341.exponent Elkies28.K28Z032.datum342.exponent
    Elkies28.K28Z032.datum340.root Elkies28.K28Z032.datum341.root Elkies28.K28Z032.datum342.root
    79757 79758 79759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum340 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum340 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum340 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum341 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum341 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum341 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum342 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum342 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum342 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146969) =
      [(79757, 2), (79758, 2), (79759, 2)])

/-- Fully split scalar CSR row 146970, above 1018763. -/
theorem row_146970 : ordinaryPi (FullData.A.row (146970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1018763) := ⟨Elkies28.K28Z032.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146970 : Fin 149155) 1018763
    Elkies28.K28Z032.datum355.translatedRoot Elkies28.K28Z032.datum356.translatedRoot Elkies28.K28Z032.datum357.translatedRoot
    Elkies28.K28Z032.datum355.exponent Elkies28.K28Z032.datum356.exponent Elkies28.K28Z032.datum357.exponent
    Elkies28.K28Z032.datum355.root Elkies28.K28Z032.datum356.root Elkies28.K28Z032.datum357.root
    79772 79773 79774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum355 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum355 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum355 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum356 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum356 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum356 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum357 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum357 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum357 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146970) =
      [(79772, 2), (79773, 2), (79774, 2)])

/-- Fully split scalar CSR row 146971, above 1018789. -/
theorem row_146971 : ordinaryPi (FullData.A.row (146971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1018789) := ⟨Elkies28.K28Z032.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146971 : Fin 149155) 1018789
    Elkies28.K28Z032.datum360.translatedRoot Elkies28.K28Z032.datum361.translatedRoot Elkies28.K28Z032.datum362.translatedRoot
    Elkies28.K28Z032.datum360.exponent Elkies28.K28Z032.datum361.exponent Elkies28.K28Z032.datum362.exponent
    Elkies28.K28Z032.datum360.root Elkies28.K28Z032.datum361.root Elkies28.K28Z032.datum362.root
    79777 79778 79779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum360 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum360 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum360 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum361 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum361 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum361 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum362 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum362 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum362 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146971) =
      [(79777, 2), (79778, 2), (79779, 2)])

/-- Fully split scalar CSR row 146972, above 1018811. -/
theorem row_146972 : ordinaryPi (FullData.A.row (146972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1018811) := ⟨Elkies28.K28Z032.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146972 : Fin 149155) 1018811
    Elkies28.K28Z032.datum363.translatedRoot Elkies28.K28Z032.datum364.translatedRoot Elkies28.K28Z032.datum365.translatedRoot
    Elkies28.K28Z032.datum363.exponent Elkies28.K28Z032.datum364.exponent Elkies28.K28Z032.datum365.exponent
    Elkies28.K28Z032.datum363.root Elkies28.K28Z032.datum364.root Elkies28.K28Z032.datum365.root
    79780 79781 79782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum363 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum363 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum363 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum364 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum364 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum364 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum365 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum365 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum365 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146972) =
      [(79780, 2), (79781, 2), (79782, 2)])

/-- Fully split scalar CSR row 146973, above 1018957. -/
theorem row_146973 : ordinaryPi (FullData.A.row (146973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1018957) := ⟨Elkies28.K28Z032.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146973 : Fin 149155) 1018957
    Elkies28.K28Z032.datum370.translatedRoot Elkies28.K28Z032.datum371.translatedRoot Elkies28.K28Z032.datum372.translatedRoot
    Elkies28.K28Z032.datum370.exponent Elkies28.K28Z032.datum371.exponent Elkies28.K28Z032.datum372.exponent
    Elkies28.K28Z032.datum370.root Elkies28.K28Z032.datum371.root Elkies28.K28Z032.datum372.root
    79787 79788 79789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum370 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum370 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum370 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum371 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum371 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum371 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum372 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum372 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum372 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146973) =
      [(79787, 2), (79788, 2), (79789, 2)])

/-- Fully split scalar CSR row 146974, above 1018967. -/
theorem row_146974 : ordinaryPi (FullData.A.row (146974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1018967) := ⟨Elkies28.K28Z032.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146974 : Fin 149155) 1018967
    Elkies28.K28Z032.datum373.translatedRoot Elkies28.K28Z032.datum374.translatedRoot Elkies28.K28Z032.datum375.translatedRoot
    Elkies28.K28Z032.datum373.exponent Elkies28.K28Z032.datum374.exponent Elkies28.K28Z032.datum375.exponent
    Elkies28.K28Z032.datum373.root Elkies28.K28Z032.datum374.root Elkies28.K28Z032.datum375.root
    79790 79791 79792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum373 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum373 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum373 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum374 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum374 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum374 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum375 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum375 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum375 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146974) =
      [(79790, 2), (79791, 2), (79792, 2)])

/-- Fully split scalar CSR row 146975, above 1019033. -/
theorem row_146975 : ordinaryPi (FullData.A.row (146975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1019033) := ⟨Elkies28.K28Z032.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146975 : Fin 149155) 1019033
    Elkies28.K28Z032.datum381.translatedRoot Elkies28.K28Z032.datum382.translatedRoot Elkies28.K28Z032.datum383.translatedRoot
    Elkies28.K28Z032.datum381.exponent Elkies28.K28Z032.datum382.exponent Elkies28.K28Z032.datum383.exponent
    Elkies28.K28Z032.datum381.root Elkies28.K28Z032.datum382.root Elkies28.K28Z032.datum383.root
    79798 79799 79800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum381 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum381 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum381 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum382 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum382 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum382 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum383 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum383 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum383 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146975) =
      [(79798, 2), (79799, 2), (79800, 2)])

/-- Fully split scalar CSR row 146976, above 1019177. -/
theorem row_146976 : ordinaryPi (FullData.A.row (146976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1019177) := ⟨Elkies28.K28Z032.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146976 : Fin 149155) 1019177
    Elkies28.K28Z032.datum389.translatedRoot Elkies28.K28Z032.datum390.translatedRoot Elkies28.K28Z032.datum391.translatedRoot
    Elkies28.K28Z032.datum389.exponent Elkies28.K28Z032.datum390.exponent Elkies28.K28Z032.datum391.exponent
    Elkies28.K28Z032.datum389.root Elkies28.K28Z032.datum390.root Elkies28.K28Z032.datum391.root
    79806 79807 79808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum389 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum389 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum389 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum390 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum390 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum390 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum391 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum391 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum391 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146976) =
      [(79806, 2), (79807, 2), (79808, 2)])

/-- Fully split scalar CSR row 146977, above 1019353. -/
theorem row_146977 : ordinaryPi (FullData.A.row (146977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1019353) := ⟨Elkies28.K28Z032.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146977 : Fin 149155) 1019353
    Elkies28.K28Z032.datum399.translatedRoot Elkies28.K28Z032.datum400.translatedRoot Elkies28.K28Z032.datum401.translatedRoot
    Elkies28.K28Z032.datum399.exponent Elkies28.K28Z032.datum400.exponent Elkies28.K28Z032.datum401.exponent
    Elkies28.K28Z032.datum399.root Elkies28.K28Z032.datum400.root Elkies28.K28Z032.datum401.root
    79816 79817 79818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum399 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum399 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum399 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum400 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum400 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum400 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum401 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum401 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum401 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146977) =
      [(79816, 2), (79817, 2), (79818, 2)])

/-- Fully split scalar CSR row 146978, above 1019471. -/
theorem row_146978 : ordinaryPi (FullData.A.row (146978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1019471) := ⟨Elkies28.K28Z032.datum405.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146978 : Fin 149155) 1019471
    Elkies28.K28Z032.datum405.translatedRoot Elkies28.K28Z032.datum406.translatedRoot Elkies28.K28Z032.datum407.translatedRoot
    Elkies28.K28Z032.datum405.exponent Elkies28.K28Z032.datum406.exponent Elkies28.K28Z032.datum407.exponent
    Elkies28.K28Z032.datum405.root Elkies28.K28Z032.datum406.root Elkies28.K28Z032.datum407.root
    79822 79823 79824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum405 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum405 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum405 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum406 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum406 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum406 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum407 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum407 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum407 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146978) =
      [(79822, 2), (79823, 2), (79824, 2)])

/-- Fully split scalar CSR row 146979, above 1019533. -/
theorem row_146979 : ordinaryPi (FullData.A.row (146979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1019533) := ⟨Elkies28.K28Z032.datum411.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146979 : Fin 149155) 1019533
    Elkies28.K28Z032.datum411.translatedRoot Elkies28.K28Z032.datum412.translatedRoot Elkies28.K28Z032.datum413.translatedRoot
    Elkies28.K28Z032.datum411.exponent Elkies28.K28Z032.datum412.exponent Elkies28.K28Z032.datum413.exponent
    Elkies28.K28Z032.datum411.root Elkies28.K28Z032.datum412.root Elkies28.K28Z032.datum413.root
    79828 79829 79830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum411 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum411 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum411 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum412 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum412 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum412 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum413 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum413 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum413 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146979) =
      [(79828, 2), (79829, 2), (79830, 2)])

/-- Fully split scalar CSR row 146980, above 1019639. -/
theorem row_146980 : ordinaryPi (FullData.A.row (146980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1019639) := ⟨Elkies28.K28Z032.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146980 : Fin 149155) 1019639
    Elkies28.K28Z032.datum415.translatedRoot Elkies28.K28Z032.datum416.translatedRoot Elkies28.K28Z032.datum417.translatedRoot
    Elkies28.K28Z032.datum415.exponent Elkies28.K28Z032.datum416.exponent Elkies28.K28Z032.datum417.exponent
    Elkies28.K28Z032.datum415.root Elkies28.K28Z032.datum416.root Elkies28.K28Z032.datum417.root
    79832 79833 79834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum415 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum415 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum415 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum416 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum416 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum416 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum417 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum417 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum417 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146980) =
      [(79832, 2), (79833, 2), (79834, 2)])

/-- Fully split scalar CSR row 146981, above 1019663. -/
theorem row_146981 : ordinaryPi (FullData.A.row (146981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1019663) := ⟨Elkies28.K28Z032.datum419.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146981 : Fin 149155) 1019663
    Elkies28.K28Z032.datum419.translatedRoot Elkies28.K28Z032.datum420.translatedRoot Elkies28.K28Z032.datum421.translatedRoot
    Elkies28.K28Z032.datum419.exponent Elkies28.K28Z032.datum420.exponent Elkies28.K28Z032.datum421.exponent
    Elkies28.K28Z032.datum419.root Elkies28.K28Z032.datum420.root Elkies28.K28Z032.datum421.root
    79836 79837 79838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum419 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum419 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum419 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum420 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum420 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum420 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum421 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum421 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum421 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146981) =
      [(79836, 2), (79837, 2), (79838, 2)])

/-- Fully split scalar CSR row 146982, above 1019687. -/
theorem row_146982 : ordinaryPi (FullData.A.row (146982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1019687) := ⟨Elkies28.K28Z032.datum422.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146982 : Fin 149155) 1019687
    Elkies28.K28Z032.datum422.translatedRoot Elkies28.K28Z032.datum423.translatedRoot Elkies28.K28Z032.datum424.translatedRoot
    Elkies28.K28Z032.datum422.exponent Elkies28.K28Z032.datum423.exponent Elkies28.K28Z032.datum424.exponent
    Elkies28.K28Z032.datum422.root Elkies28.K28Z032.datum423.root Elkies28.K28Z032.datum424.root
    79839 79840 79841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum422 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum422 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum422 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum423 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum423 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum423 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum424 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum424 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum424 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146982) =
      [(79839, 2), (79840, 2), (79841, 2)])

/-- Fully split scalar CSR row 146983, above 1019717. -/
theorem row_146983 : ordinaryPi (FullData.A.row (146983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1019717) := ⟨Elkies28.K28Z032.datum427.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146983 : Fin 149155) 1019717
    Elkies28.K28Z032.datum427.translatedRoot Elkies28.K28Z032.datum428.translatedRoot Elkies28.K28Z032.datum429.translatedRoot
    Elkies28.K28Z032.datum427.exponent Elkies28.K28Z032.datum428.exponent Elkies28.K28Z032.datum429.exponent
    Elkies28.K28Z032.datum427.root Elkies28.K28Z032.datum428.root Elkies28.K28Z032.datum429.root
    79844 79845 79846
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum427 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum427 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum427 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum428 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum428 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum428 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum429 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum429 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum429 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79846, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146983) =
      [(79844, 2), (79845, 2), (79846, 2)])

/-- Fully split scalar CSR row 146984, above 1019731. -/
theorem row_146984 : ordinaryPi (FullData.A.row (146984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1019731) := ⟨Elkies28.K28Z032.datum430.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146984 : Fin 149155) 1019731
    Elkies28.K28Z032.datum430.translatedRoot Elkies28.K28Z032.datum431.translatedRoot Elkies28.K28Z032.datum432.translatedRoot
    Elkies28.K28Z032.datum430.exponent Elkies28.K28Z032.datum431.exponent Elkies28.K28Z032.datum432.exponent
    Elkies28.K28Z032.datum430.root Elkies28.K28Z032.datum431.root Elkies28.K28Z032.datum432.root
    79847 79848 79849
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum430 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum430 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum430 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum431 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum431 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum431 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum432 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum432 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum432 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79849, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146984) =
      [(79847, 2), (79848, 2), (79849, 2)])

/-- Fully split scalar CSR row 146985, above 1019861. -/
theorem row_146985 : ordinaryPi (FullData.A.row (146985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1019861) := ⟨Elkies28.K28Z032.datum441.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146985 : Fin 149155) 1019861
    Elkies28.K28Z032.datum441.translatedRoot Elkies28.K28Z032.datum442.translatedRoot Elkies28.K28Z032.datum443.translatedRoot
    Elkies28.K28Z032.datum441.exponent Elkies28.K28Z032.datum442.exponent Elkies28.K28Z032.datum443.exponent
    Elkies28.K28Z032.datum441.root Elkies28.K28Z032.datum442.root Elkies28.K28Z032.datum443.root
    79858 79859 79860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum441 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum441 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum441 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum442 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum442 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum442 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum443 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum443 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum443 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146985) =
      [(79858, 2), (79859, 2), (79860, 2)])

/-- Fully split scalar CSR row 146986, above 1020079. -/
theorem row_146986 : ordinaryPi (FullData.A.row (146986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020079) := ⟨Elkies28.K28Z032.datum454.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146986 : Fin 149155) 1020079
    Elkies28.K28Z032.datum454.translatedRoot Elkies28.K28Z032.datum455.translatedRoot Elkies28.K28Z032.datum456.translatedRoot
    Elkies28.K28Z032.datum454.exponent Elkies28.K28Z032.datum455.exponent Elkies28.K28Z032.datum456.exponent
    Elkies28.K28Z032.datum454.root Elkies28.K28Z032.datum455.root Elkies28.K28Z032.datum456.root
    79871 79872 79873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum454 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum454 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum454 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum455 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum455 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum455 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum456 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum456 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum456 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146986) =
      [(79871, 2), (79872, 2), (79873, 2)])

/-- Fully split scalar CSR row 146987, above 1020101. -/
theorem row_146987 : ordinaryPi (FullData.A.row (146987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020101) := ⟨Elkies28.K28Z032.datum457.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146987 : Fin 149155) 1020101
    Elkies28.K28Z032.datum457.translatedRoot Elkies28.K28Z032.datum458.translatedRoot Elkies28.K28Z032.datum459.translatedRoot
    Elkies28.K28Z032.datum457.exponent Elkies28.K28Z032.datum458.exponent Elkies28.K28Z032.datum459.exponent
    Elkies28.K28Z032.datum457.root Elkies28.K28Z032.datum458.root Elkies28.K28Z032.datum459.root
    79874 79875 79876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum457 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum457 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum457 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum458 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum458 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum458 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum459 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum459 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum459 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146987) =
      [(79874, 2), (79875, 2), (79876, 2)])

/-- Fully split scalar CSR row 146988, above 1020113. -/
theorem row_146988 : ordinaryPi (FullData.A.row (146988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020113) := ⟨Elkies28.K28Z032.datum461.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146988 : Fin 149155) 1020113
    Elkies28.K28Z032.datum461.translatedRoot Elkies28.K28Z032.datum462.translatedRoot Elkies28.K28Z032.datum463.translatedRoot
    Elkies28.K28Z032.datum461.exponent Elkies28.K28Z032.datum462.exponent Elkies28.K28Z032.datum463.exponent
    Elkies28.K28Z032.datum461.root Elkies28.K28Z032.datum462.root Elkies28.K28Z032.datum463.root
    79878 79879 79880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum461 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum461 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum461 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum462 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum462 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum462 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum463 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum463 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum463 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146988) =
      [(79878, 2), (79879, 2), (79880, 2)])

/-- Fully split scalar CSR row 146989, above 1020233. -/
theorem row_146989 : ordinaryPi (FullData.A.row (146989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020233) := ⟨Elkies28.K28Z032.datum467.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146989 : Fin 149155) 1020233
    Elkies28.K28Z032.datum467.translatedRoot Elkies28.K28Z032.datum468.translatedRoot Elkies28.K28Z032.datum469.translatedRoot
    Elkies28.K28Z032.datum467.exponent Elkies28.K28Z032.datum468.exponent Elkies28.K28Z032.datum469.exponent
    Elkies28.K28Z032.datum467.root Elkies28.K28Z032.datum468.root Elkies28.K28Z032.datum469.root
    79884 79885 79886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum467 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum467 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum467 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum468 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum468 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum468 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum469 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum469 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum469 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146989) =
      [(79884, 2), (79885, 2), (79886, 2)])

/-- Fully split scalar CSR row 146990, above 1020353. -/
theorem row_146990 : ordinaryPi (FullData.A.row (146990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020353) := ⟨Elkies28.K28Z032.datum472.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146990 : Fin 149155) 1020353
    Elkies28.K28Z032.datum472.translatedRoot Elkies28.K28Z032.datum473.translatedRoot Elkies28.K28Z032.datum474.translatedRoot
    Elkies28.K28Z032.datum472.exponent Elkies28.K28Z032.datum473.exponent Elkies28.K28Z032.datum474.exponent
    Elkies28.K28Z032.datum472.root Elkies28.K28Z032.datum473.root Elkies28.K28Z032.datum474.root
    79889 79890 79891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum472 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum472 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum472 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum473 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum473 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum473 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum474 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum474 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum474 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146990) =
      [(79889, 2), (79890, 2), (79891, 2)])

/-- Fully split scalar CSR row 146991, above 1020389. -/
theorem row_146991 : ordinaryPi (FullData.A.row (146991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020389) := ⟨Elkies28.K28Z032.datum475.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146991 : Fin 149155) 1020389
    Elkies28.K28Z032.datum475.translatedRoot Elkies28.K28Z032.datum476.translatedRoot Elkies28.K28Z032.datum477.translatedRoot
    Elkies28.K28Z032.datum475.exponent Elkies28.K28Z032.datum476.exponent Elkies28.K28Z032.datum477.exponent
    Elkies28.K28Z032.datum475.root Elkies28.K28Z032.datum476.root Elkies28.K28Z032.datum477.root
    79892 79893 79894
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum475 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum475 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum475 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum476 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum476 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum476 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum477 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum477 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum477 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79894, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146991) =
      [(79892, 2), (79893, 2), (79894, 2)])

/-- Fully split scalar CSR row 146992, above 1020451. -/
theorem row_146992 : ordinaryPi (FullData.A.row (146992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020451) := ⟨Elkies28.K28Z032.datum481.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146992 : Fin 149155) 1020451
    Elkies28.K28Z032.datum481.translatedRoot Elkies28.K28Z032.datum482.translatedRoot Elkies28.K28Z032.datum483.translatedRoot
    Elkies28.K28Z032.datum481.exponent Elkies28.K28Z032.datum482.exponent Elkies28.K28Z032.datum483.exponent
    Elkies28.K28Z032.datum481.root Elkies28.K28Z032.datum482.root Elkies28.K28Z032.datum483.root
    79898 79899 79900
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum481 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum481 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum481 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum482 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum482 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum482 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum483 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum483 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum483 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79900, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146992) =
      [(79898, 2), (79899, 2), (79900, 2)])

/-- Fully split scalar CSR row 146993, above 1020823. -/
theorem row_146993 : ordinaryPi (FullData.A.row (146993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020823) := ⟨Elkies28.K28Z032.datum500.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146993 : Fin 149155) 1020823
    Elkies28.K28Z032.datum500.translatedRoot Elkies28.K28Z032.datum501.translatedRoot Elkies28.K28Z032.datum502.translatedRoot
    Elkies28.K28Z032.datum500.exponent Elkies28.K28Z032.datum501.exponent Elkies28.K28Z032.datum502.exponent
    Elkies28.K28Z032.datum500.root Elkies28.K28Z032.datum501.root Elkies28.K28Z032.datum502.root
    79917 79918 79919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum500 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum500 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum500 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum501 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum501 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum501 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum502 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum502 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum502 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146993) =
      [(79917, 2), (79918, 2), (79919, 2)])

/-- Fully split scalar CSR row 146994, above 1020841. -/
theorem row_146994 : ordinaryPi (FullData.A.row (146994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020841) := ⟨Elkies28.K28Z032.datum505.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146994 : Fin 149155) 1020841
    Elkies28.K28Z032.datum505.translatedRoot Elkies28.K28Z032.datum506.translatedRoot Elkies28.K28Z032.datum507.translatedRoot
    Elkies28.K28Z032.datum505.exponent Elkies28.K28Z032.datum506.exponent Elkies28.K28Z032.datum507.exponent
    Elkies28.K28Z032.datum505.root Elkies28.K28Z032.datum506.root Elkies28.K28Z032.datum507.root
    79922 79923 79924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum505 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum505 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum505 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum506 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum506 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum506 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum507 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum507 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum507 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146994) =
      [(79922, 2), (79923, 2), (79924, 2)])

/-- Fully split scalar CSR row 146995, above 1020853. -/
theorem row_146995 : ordinaryPi (FullData.A.row (146995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020853) := ⟨Elkies28.K28Z032.datum509.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146995 : Fin 149155) 1020853
    Elkies28.K28Z032.datum509.translatedRoot Elkies28.K28Z032.datum510.translatedRoot Elkies28.K28Z032.datum511.translatedRoot
    Elkies28.K28Z032.datum509.exponent Elkies28.K28Z032.datum510.exponent Elkies28.K28Z032.datum511.exponent
    Elkies28.K28Z032.datum509.root Elkies28.K28Z032.datum510.root Elkies28.K28Z032.datum511.root
    79926 79927 79928
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum509 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum509 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum509 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum510 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum510 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum510 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum511 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum511 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum511 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79928, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146995) =
      [(79926, 2), (79927, 2), (79928, 2)])

/-- Fully split scalar CSR row 146996, above 1020881. -/
theorem row_146996 : ordinaryPi (FullData.A.row (146996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020881) := ⟨Elkies28.K28Z032.datum512.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146996 : Fin 149155) 1020881
    Elkies28.K28Z032.datum512.translatedRoot Elkies28.K28Z032.datum513.translatedRoot Elkies28.K28Z032.datum514.translatedRoot
    Elkies28.K28Z032.datum512.exponent Elkies28.K28Z032.datum513.exponent Elkies28.K28Z032.datum514.exponent
    Elkies28.K28Z032.datum512.root Elkies28.K28Z032.datum513.root Elkies28.K28Z032.datum514.root
    79929 79930 79931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum512 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum512 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum512 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum513 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum513 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum513 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum514 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum514 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum514 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146996) =
      [(79929, 2), (79930, 2), (79931, 2)])

/-- Fully split scalar CSR row 146997, above 1020973. -/
theorem row_146997 : ordinaryPi (FullData.A.row (146997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020973) := ⟨Elkies28.K28Z032.datum519.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146997 : Fin 149155) 1020973
    Elkies28.K28Z032.datum519.translatedRoot Elkies28.K28Z032.datum520.translatedRoot Elkies28.K28Z032.datum521.translatedRoot
    Elkies28.K28Z032.datum519.exponent Elkies28.K28Z032.datum520.exponent Elkies28.K28Z032.datum521.exponent
    Elkies28.K28Z032.datum519.root Elkies28.K28Z032.datum520.root Elkies28.K28Z032.datum521.root
    79936 79937 79938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum519 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum519 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum519 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum520 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum520 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum520 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum521 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum521 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum521 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146997) =
      [(79936, 2), (79937, 2), (79938, 2)])

/-- Fully split scalar CSR row 146998, above 1020977. -/
theorem row_146998 : ordinaryPi (FullData.A.row (146998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020977) := ⟨Elkies28.K28Z032.datum522.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146998 : Fin 149155) 1020977
    Elkies28.K28Z032.datum522.translatedRoot Elkies28.K28Z032.datum523.translatedRoot Elkies28.K28Z032.datum524.translatedRoot
    Elkies28.K28Z032.datum522.exponent Elkies28.K28Z032.datum523.exponent Elkies28.K28Z032.datum524.exponent
    Elkies28.K28Z032.datum522.root Elkies28.K28Z032.datum523.root Elkies28.K28Z032.datum524.root
    79939 79940 79941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum522 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum522 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum522 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum523 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum523 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum523 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum524 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum524 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum524 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146998) =
      [(79939, 2), (79940, 2), (79941, 2)])

/-- Fully split scalar CSR row 146999, above 1020979. -/
theorem row_146999 : ordinaryPi (FullData.A.row (146999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1020979) := ⟨Elkies28.K28Z032.datum525.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146999 : Fin 149155) 1020979
    Elkies28.K28Z032.datum525.translatedRoot Elkies28.K28Z032.datum526.translatedRoot Elkies28.K28Z032.datum527.translatedRoot
    Elkies28.K28Z032.datum525.exponent Elkies28.K28Z032.datum526.exponent Elkies28.K28Z032.datum527.exponent
    Elkies28.K28Z032.datum525.root Elkies28.K28Z032.datum526.root Elkies28.K28Z032.datum527.root
    79942 79943 79944
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum525 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum525 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum525 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum526 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum526 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum526 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum527 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum527 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum527 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79944, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146999) =
      [(79942, 2), (79943, 2), (79944, 2)])

/-- Fully split scalar CSR row 147000, above 1021001. -/
theorem row_147000 : ordinaryPi (FullData.A.row (147000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021001) := ⟨Elkies28.K28Z032.datum531.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147000 : Fin 149155) 1021001
    Elkies28.K28Z032.datum531.translatedRoot Elkies28.K28Z032.datum532.translatedRoot Elkies28.K28Z032.datum533.translatedRoot
    Elkies28.K28Z032.datum531.exponent Elkies28.K28Z032.datum532.exponent Elkies28.K28Z032.datum533.exponent
    Elkies28.K28Z032.datum531.root Elkies28.K28Z032.datum532.root Elkies28.K28Z032.datum533.root
    79948 79949 79950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum531 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum531 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum531 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum532 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum532 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum532 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum533 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum533 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum533 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147000) =
      [(79948, 2), (79949, 2), (79950, 2)])

/-- Fully split scalar CSR row 147001, above 1021159. -/
theorem row_147001 : ordinaryPi (FullData.A.row (147001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021159) := ⟨Elkies28.K28Z032.datum540.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147001 : Fin 149155) 1021159
    Elkies28.K28Z032.datum540.translatedRoot Elkies28.K28Z032.datum541.translatedRoot Elkies28.K28Z032.datum542.translatedRoot
    Elkies28.K28Z032.datum540.exponent Elkies28.K28Z032.datum541.exponent Elkies28.K28Z032.datum542.exponent
    Elkies28.K28Z032.datum540.root Elkies28.K28Z032.datum541.root Elkies28.K28Z032.datum542.root
    79957 79958 79959
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum540 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum540 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum540 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum541 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum541 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum541 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum542 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum542 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum542 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79959, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147001) =
      [(79957, 2), (79958, 2), (79959, 2)])

/-- Fully split scalar CSR row 147002, above 1021183. -/
theorem row_147002 : ordinaryPi (FullData.A.row (147002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021183) := ⟨Elkies28.K28Z032.datum543.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147002 : Fin 149155) 1021183
    Elkies28.K28Z032.datum543.translatedRoot Elkies28.K28Z032.datum544.translatedRoot Elkies28.K28Z032.datum545.translatedRoot
    Elkies28.K28Z032.datum543.exponent Elkies28.K28Z032.datum544.exponent Elkies28.K28Z032.datum545.exponent
    Elkies28.K28Z032.datum543.root Elkies28.K28Z032.datum544.root Elkies28.K28Z032.datum545.root
    79960 79961 79962
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum543 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum543 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum543 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum544 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum544 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum544 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum545 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum545 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum545 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79962, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147002) =
      [(79960, 2), (79961, 2), (79962, 2)])

/-- Fully split scalar CSR row 147003, above 1021199. -/
theorem row_147003 : ordinaryPi (FullData.A.row (147003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021199) := ⟨Elkies28.K28Z032.datum546.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147003 : Fin 149155) 1021199
    Elkies28.K28Z032.datum546.translatedRoot Elkies28.K28Z032.datum547.translatedRoot Elkies28.K28Z032.datum548.translatedRoot
    Elkies28.K28Z032.datum546.exponent Elkies28.K28Z032.datum547.exponent Elkies28.K28Z032.datum548.exponent
    Elkies28.K28Z032.datum546.root Elkies28.K28Z032.datum547.root Elkies28.K28Z032.datum548.root
    79963 79964 79965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum546 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum546 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum546 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum547 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum547 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum547 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum548 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum548 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum548 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147003) =
      [(79963, 2), (79964, 2), (79965, 2)])

/-- Fully split scalar CSR row 147004, above 1021253. -/
theorem row_147004 : ordinaryPi (FullData.A.row (147004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021253) := ⟨Elkies28.K28Z032.datum550.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147004 : Fin 149155) 1021253
    Elkies28.K28Z032.datum550.translatedRoot Elkies28.K28Z032.datum551.translatedRoot Elkies28.K28Z032.datum552.translatedRoot
    Elkies28.K28Z032.datum550.exponent Elkies28.K28Z032.datum551.exponent Elkies28.K28Z032.datum552.exponent
    Elkies28.K28Z032.datum550.root Elkies28.K28Z032.datum551.root Elkies28.K28Z032.datum552.root
    79967 79968 79969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum550 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum550 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum550 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum551 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum551 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum551 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum552 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum552 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum552 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147004) =
      [(79967, 2), (79968, 2), (79969, 2)])

/-- Fully split scalar CSR row 147005, above 1021259. -/
theorem row_147005 : ordinaryPi (FullData.A.row (147005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021259) := ⟨Elkies28.K28Z032.datum553.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147005 : Fin 149155) 1021259
    Elkies28.K28Z032.datum553.translatedRoot Elkies28.K28Z032.datum554.translatedRoot Elkies28.K28Z032.datum555.translatedRoot
    Elkies28.K28Z032.datum553.exponent Elkies28.K28Z032.datum554.exponent Elkies28.K28Z032.datum555.exponent
    Elkies28.K28Z032.datum553.root Elkies28.K28Z032.datum554.root Elkies28.K28Z032.datum555.root
    79970 79971 79972
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum553 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum553 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum553 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum554 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum554 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum554 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum555 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum555 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum555 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79972, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147005) =
      [(79970, 2), (79971, 2), (79972, 2)])

/-- Fully split scalar CSR row 147006, above 1021291. -/
theorem row_147006 : ordinaryPi (FullData.A.row (147006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021291) := ⟨Elkies28.K28Z032.datum558.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147006 : Fin 149155) 1021291
    Elkies28.K28Z032.datum558.translatedRoot Elkies28.K28Z032.datum559.translatedRoot Elkies28.K28Z032.datum560.translatedRoot
    Elkies28.K28Z032.datum558.exponent Elkies28.K28Z032.datum559.exponent Elkies28.K28Z032.datum560.exponent
    Elkies28.K28Z032.datum558.root Elkies28.K28Z032.datum559.root Elkies28.K28Z032.datum560.root
    79975 79976 79977
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum558 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum558 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum558 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum559 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum559 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum559 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum560 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum560 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum560 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79977, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147006) =
      [(79975, 2), (79976, 2), (79977, 2)])

/-- Fully split scalar CSR row 147007, above 1021303. -/
theorem row_147007 : ordinaryPi (FullData.A.row (147007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021303) := ⟨Elkies28.K28Z032.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147007 : Fin 149155) 1021303
    Elkies28.K28Z032.datum562.translatedRoot Elkies28.K28Z032.datum563.translatedRoot Elkies28.K28Z032.datum564.translatedRoot
    Elkies28.K28Z032.datum562.exponent Elkies28.K28Z032.datum563.exponent Elkies28.K28Z032.datum564.exponent
    Elkies28.K28Z032.datum562.root Elkies28.K28Z032.datum563.root Elkies28.K28Z032.datum564.root
    79979 79980 79981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum562 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum562 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum562 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum563 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum563 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum563 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum564 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum564 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum564 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147007) =
      [(79979, 2), (79980, 2), (79981, 2)])

/-- Fully split scalar CSR row 147008, above 1021457. -/
theorem row_147008 : ordinaryPi (FullData.A.row (147008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021457) := ⟨Elkies28.K28Z032.datum570.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147008 : Fin 149155) 1021457
    Elkies28.K28Z032.datum570.translatedRoot Elkies28.K28Z032.datum571.translatedRoot Elkies28.K28Z032.datum572.translatedRoot
    Elkies28.K28Z032.datum570.exponent Elkies28.K28Z032.datum571.exponent Elkies28.K28Z032.datum572.exponent
    Elkies28.K28Z032.datum570.root Elkies28.K28Z032.datum571.root Elkies28.K28Z032.datum572.root
    79987 79988 79989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum570 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum570 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum570 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum571 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum571 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum571 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum572 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum572 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum572 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147008) =
      [(79987, 2), (79988, 2), (79989, 2)])

/-- Fully split scalar CSR row 147009, above 1021577. -/
theorem row_147009 : ordinaryPi (FullData.A.row (147009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021577) := ⟨Elkies28.K28Z032.datum577.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147009 : Fin 149155) 1021577
    Elkies28.K28Z032.datum577.translatedRoot Elkies28.K28Z032.datum578.translatedRoot Elkies28.K28Z032.datum579.translatedRoot
    Elkies28.K28Z032.datum577.exponent Elkies28.K28Z032.datum578.exponent Elkies28.K28Z032.datum579.exponent
    Elkies28.K28Z032.datum577.root Elkies28.K28Z032.datum578.root Elkies28.K28Z032.datum579.root
    79994 79995 79996
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum577 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum577 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum577 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum578 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum578 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum578 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum579 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum579 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum579 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79996, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147009) =
      [(79994, 2), (79995, 2), (79996, 2)])

/-- Fully split scalar CSR row 147010, above 1021627. -/
theorem row_147010 : ordinaryPi (FullData.A.row (147010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021627) := ⟨Elkies28.K28Z032.datum580.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147010 : Fin 149155) 1021627
    Elkies28.K28Z032.datum580.translatedRoot Elkies28.K28Z032.datum581.translatedRoot Elkies28.K28Z032.datum582.translatedRoot
    Elkies28.K28Z032.datum580.exponent Elkies28.K28Z032.datum581.exponent Elkies28.K28Z032.datum582.exponent
    Elkies28.K28Z032.datum580.root Elkies28.K28Z032.datum581.root Elkies28.K28Z032.datum582.root
    79997 79998 79999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum580 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum580 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum580 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum581 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum581 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum581 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum582 ∈ Elkies28.K28C399.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum582 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum582 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147010) =
      [(79997, 2), (79998, 2), (79999, 2)])

/-- Fully split scalar CSR row 147011, above 1021747. -/
theorem row_147011 : ordinaryPi (FullData.A.row (147011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021747) := ⟨Elkies28.K28Z032.datum587.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147011 : Fin 149155) 1021747
    Elkies28.K28Z032.datum587.translatedRoot Elkies28.K28Z032.datum588.translatedRoot Elkies28.K28Z032.datum589.translatedRoot
    Elkies28.K28Z032.datum587.exponent Elkies28.K28Z032.datum588.exponent Elkies28.K28Z032.datum589.exponent
    Elkies28.K28Z032.datum587.root Elkies28.K28Z032.datum588.root Elkies28.K28Z032.datum589.root
    80004 80005 80006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum587 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum587 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum587 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum588 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum588 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum588 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum589 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum589 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum589 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147011) =
      [(80004, 2), (80005, 2), (80006, 2)])

/-- Fully split scalar CSR row 147012, above 1021777. -/
theorem row_147012 : ordinaryPi (FullData.A.row (147012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021777) := ⟨Elkies28.K28Z032.datum592.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147012 : Fin 149155) 1021777
    Elkies28.K28Z032.datum592.translatedRoot Elkies28.K28Z032.datum593.translatedRoot Elkies28.K28Z032.datum594.translatedRoot
    Elkies28.K28Z032.datum592.exponent Elkies28.K28Z032.datum593.exponent Elkies28.K28Z032.datum594.exponent
    Elkies28.K28Z032.datum592.root Elkies28.K28Z032.datum593.root Elkies28.K28Z032.datum594.root
    80009 80010 80011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum592 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum592 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum592 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum593 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum593 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum593 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum594 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum594 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum594 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147012) =
      [(80009, 2), (80010, 2), (80011, 2)])

/-- Fully split scalar CSR row 147013, above 1021793. -/
theorem row_147013 : ordinaryPi (FullData.A.row (147013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021793) := ⟨Elkies28.K28Z032.datum595.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147013 : Fin 149155) 1021793
    Elkies28.K28Z032.datum595.translatedRoot Elkies28.K28Z032.datum596.translatedRoot Elkies28.K28Z032.datum597.translatedRoot
    Elkies28.K28Z032.datum595.exponent Elkies28.K28Z032.datum596.exponent Elkies28.K28Z032.datum597.exponent
    Elkies28.K28Z032.datum595.root Elkies28.K28Z032.datum596.root Elkies28.K28Z032.datum597.root
    80012 80013 80014
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum595 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum595 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum595 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum596 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum596 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum596 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum597 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum597 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum597 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80014, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147013) =
      [(80012, 2), (80013, 2), (80014, 2)])

/-- Fully split scalar CSR row 147014, above 1021907. -/
theorem row_147014 : ordinaryPi (FullData.A.row (147014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1021907) := ⟨Elkies28.K28Z032.datum601.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147014 : Fin 149155) 1021907
    Elkies28.K28Z032.datum601.translatedRoot Elkies28.K28Z032.datum602.translatedRoot Elkies28.K28Z032.datum603.translatedRoot
    Elkies28.K28Z032.datum601.exponent Elkies28.K28Z032.datum602.exponent Elkies28.K28Z032.datum603.exponent
    Elkies28.K28Z032.datum601.root Elkies28.K28Z032.datum602.root Elkies28.K28Z032.datum603.root
    80018 80019 80020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum601 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum601 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum601 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum602 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum602 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum602 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum603 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum603 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum603 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147014) =
      [(80018, 2), (80019, 2), (80020, 2)])

/-- Fully split scalar CSR row 147015, above 1022059. -/
theorem row_147015 : ordinaryPi (FullData.A.row (147015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022059) := ⟨Elkies28.K28Z032.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147015 : Fin 149155) 1022059
    Elkies28.K28Z032.datum610.translatedRoot Elkies28.K28Z032.datum611.translatedRoot Elkies28.K28Z032.datum612.translatedRoot
    Elkies28.K28Z032.datum610.exponent Elkies28.K28Z032.datum611.exponent Elkies28.K28Z032.datum612.exponent
    Elkies28.K28Z032.datum610.root Elkies28.K28Z032.datum611.root Elkies28.K28Z032.datum612.root
    80027 80028 80029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum610 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum610 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum610 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum611 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum611 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum611 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum612 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum612 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum612 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147015) =
      [(80027, 2), (80028, 2), (80029, 2)])

/-- Fully split scalar CSR row 147016, above 1022179. -/
theorem row_147016 : ordinaryPi (FullData.A.row (147016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022179) := ⟨Elkies28.K28Z032.datum619.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147016 : Fin 149155) 1022179
    Elkies28.K28Z032.datum619.translatedRoot Elkies28.K28Z032.datum620.translatedRoot Elkies28.K28Z032.datum621.translatedRoot
    Elkies28.K28Z032.datum619.exponent Elkies28.K28Z032.datum620.exponent Elkies28.K28Z032.datum621.exponent
    Elkies28.K28Z032.datum619.root Elkies28.K28Z032.datum620.root Elkies28.K28Z032.datum621.root
    80036 80037 80038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum619 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum619 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum619 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum620 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum620 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum620 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum621 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum621 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum621 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147016) =
      [(80036, 2), (80037, 2), (80038, 2)])

/-- Fully split scalar CSR row 147017, above 1022303. -/
theorem row_147017 : ordinaryPi (FullData.A.row (147017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022303) := ⟨Elkies28.K28Z032.datum630.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147017 : Fin 149155) 1022303
    Elkies28.K28Z032.datum630.translatedRoot Elkies28.K28Z032.datum631.translatedRoot Elkies28.K28Z032.datum632.translatedRoot
    Elkies28.K28Z032.datum630.exponent Elkies28.K28Z032.datum631.exponent Elkies28.K28Z032.datum632.exponent
    Elkies28.K28Z032.datum630.root Elkies28.K28Z032.datum631.root Elkies28.K28Z032.datum632.root
    80047 80048 80049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum630 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum630 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum630 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum631 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum631 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum631 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum632 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum632 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum632 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147017) =
      [(80047, 2), (80048, 2), (80049, 2)])

/-- Fully split scalar CSR row 147018, above 1022341. -/
theorem row_147018 : ordinaryPi (FullData.A.row (147018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022341) := ⟨Elkies28.K28Z032.datum633.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147018 : Fin 149155) 1022341
    Elkies28.K28Z032.datum633.translatedRoot Elkies28.K28Z032.datum634.translatedRoot Elkies28.K28Z032.datum635.translatedRoot
    Elkies28.K28Z032.datum633.exponent Elkies28.K28Z032.datum634.exponent Elkies28.K28Z032.datum635.exponent
    Elkies28.K28Z032.datum633.root Elkies28.K28Z032.datum634.root Elkies28.K28Z032.datum635.root
    80050 80051 80052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum633 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum633 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum633 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum634 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum634 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum634 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum635 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum635 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum635 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147018) =
      [(80050, 2), (80051, 2), (80052, 2)])

/-- Fully split scalar CSR row 147019, above 1022507. -/
theorem row_147019 : ordinaryPi (FullData.A.row (147019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022507) := ⟨Elkies28.K28Z032.datum643.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147019 : Fin 149155) 1022507
    Elkies28.K28Z032.datum643.translatedRoot Elkies28.K28Z032.datum644.translatedRoot Elkies28.K28Z032.datum645.translatedRoot
    Elkies28.K28Z032.datum643.exponent Elkies28.K28Z032.datum644.exponent Elkies28.K28Z032.datum645.exponent
    Elkies28.K28Z032.datum643.root Elkies28.K28Z032.datum644.root Elkies28.K28Z032.datum645.root
    80060 80061 80062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum643 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum643 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum643 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum644 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum644 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum644 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum645 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum645 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum645 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147019) =
      [(80060, 2), (80061, 2), (80062, 2)])

/-- Fully split scalar CSR row 147020, above 1022629. -/
theorem row_147020 : ordinaryPi (FullData.A.row (147020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022629) := ⟨Elkies28.K28Z032.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147020 : Fin 149155) 1022629
    Elkies28.K28Z032.datum650.translatedRoot Elkies28.K28Z032.datum651.translatedRoot Elkies28.K28Z032.datum652.translatedRoot
    Elkies28.K28Z032.datum650.exponent Elkies28.K28Z032.datum651.exponent Elkies28.K28Z032.datum652.exponent
    Elkies28.K28Z032.datum650.root Elkies28.K28Z032.datum651.root Elkies28.K28Z032.datum652.root
    80067 80068 80069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum650 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum650 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum650 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum651 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum651 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum651 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum652 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum652 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum652 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147020) =
      [(80067, 2), (80068, 2), (80069, 2)])

/-- Fully split scalar CSR row 147021, above 1022677. -/
theorem row_147021 : ordinaryPi (FullData.A.row (147021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022677) := ⟨Elkies28.K28Z032.datum655.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147021 : Fin 149155) 1022677
    Elkies28.K28Z032.datum655.translatedRoot Elkies28.K28Z032.datum656.translatedRoot Elkies28.K28Z032.datum657.translatedRoot
    Elkies28.K28Z032.datum655.exponent Elkies28.K28Z032.datum656.exponent Elkies28.K28Z032.datum657.exponent
    Elkies28.K28Z032.datum655.root Elkies28.K28Z032.datum656.root Elkies28.K28Z032.datum657.root
    80072 80073 80074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum655 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum655 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum655 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum656 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum656 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum656 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum657 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum657 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum657 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147021) =
      [(80072, 2), (80073, 2), (80074, 2)])

/-- Fully split scalar CSR row 147022, above 1022683. -/
theorem row_147022 : ordinaryPi (FullData.A.row (147022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022683) := ⟨Elkies28.K28Z032.datum658.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147022 : Fin 149155) 1022683
    Elkies28.K28Z032.datum658.translatedRoot Elkies28.K28Z032.datum659.translatedRoot Elkies28.K28Z032.datum660.translatedRoot
    Elkies28.K28Z032.datum658.exponent Elkies28.K28Z032.datum659.exponent Elkies28.K28Z032.datum660.exponent
    Elkies28.K28Z032.datum658.root Elkies28.K28Z032.datum659.root Elkies28.K28Z032.datum660.root
    80075 80076 80077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum658 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum658 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum658 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum659 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum659 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum659 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum660 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum660 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum660 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147022) =
      [(80075, 2), (80076, 2), (80077, 2)])

/-- Fully split scalar CSR row 147023, above 1022797. -/
theorem row_147023 : ordinaryPi (FullData.A.row (147023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022797) := ⟨Elkies28.K28Z032.datum665.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147023 : Fin 149155) 1022797
    Elkies28.K28Z032.datum665.translatedRoot Elkies28.K28Z032.datum666.translatedRoot Elkies28.K28Z032.datum667.translatedRoot
    Elkies28.K28Z032.datum665.exponent Elkies28.K28Z032.datum666.exponent Elkies28.K28Z032.datum667.exponent
    Elkies28.K28Z032.datum665.root Elkies28.K28Z032.datum666.root Elkies28.K28Z032.datum667.root
    80082 80083 80084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum665 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum665 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum665 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum666 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum666 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum666 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum667 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum667 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum667 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147023) =
      [(80082, 2), (80083, 2), (80084, 2)])

/-- Fully split scalar CSR row 147024, above 1022849. -/
theorem row_147024 : ordinaryPi (FullData.A.row (147024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022849) := ⟨Elkies28.K28Z032.datum670.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147024 : Fin 149155) 1022849
    Elkies28.K28Z032.datum670.translatedRoot Elkies28.K28Z032.datum671.translatedRoot Elkies28.K28Z032.datum672.translatedRoot
    Elkies28.K28Z032.datum670.exponent Elkies28.K28Z032.datum671.exponent Elkies28.K28Z032.datum672.exponent
    Elkies28.K28Z032.datum670.root Elkies28.K28Z032.datum671.root Elkies28.K28Z032.datum672.root
    80087 80088 80089
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum670 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum670 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum670 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum671 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum671 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum671 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum672 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum672 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum672 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80089, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147024) =
      [(80087, 2), (80088, 2), (80089, 2)])

/-- Fully split scalar CSR row 147025, above 1022869. -/
theorem row_147025 : ordinaryPi (FullData.A.row (147025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022869) := ⟨Elkies28.K28Z032.datum673.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147025 : Fin 149155) 1022869
    Elkies28.K28Z032.datum673.translatedRoot Elkies28.K28Z032.datum674.translatedRoot Elkies28.K28Z032.datum675.translatedRoot
    Elkies28.K28Z032.datum673.exponent Elkies28.K28Z032.datum674.exponent Elkies28.K28Z032.datum675.exponent
    Elkies28.K28Z032.datum673.root Elkies28.K28Z032.datum674.root Elkies28.K28Z032.datum675.root
    80090 80091 80092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum673 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum673 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum673 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum674 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum674 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum674 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum675 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum675 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum675 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147025) =
      [(80090, 2), (80091, 2), (80092, 2)])

/-- Fully split scalar CSR row 147026, above 1022881. -/
theorem row_147026 : ordinaryPi (FullData.A.row (147026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022881) := ⟨Elkies28.K28Z032.datum676.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147026 : Fin 149155) 1022881
    Elkies28.K28Z032.datum676.translatedRoot Elkies28.K28Z032.datum677.translatedRoot Elkies28.K28Z032.datum678.translatedRoot
    Elkies28.K28Z032.datum676.exponent Elkies28.K28Z032.datum677.exponent Elkies28.K28Z032.datum678.exponent
    Elkies28.K28Z032.datum676.root Elkies28.K28Z032.datum677.root Elkies28.K28Z032.datum678.root
    80093 80094 80095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum676 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum676 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum676 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum677 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum677 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum677 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum678 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum678 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum678 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147026) =
      [(80093, 2), (80094, 2), (80095, 2)])

/-- Fully split scalar CSR row 147027, above 1022963. -/
theorem row_147027 : ordinaryPi (FullData.A.row (147027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022963) := ⟨Elkies28.K28Z032.datum681.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147027 : Fin 149155) 1022963
    Elkies28.K28Z032.datum681.translatedRoot Elkies28.K28Z032.datum682.translatedRoot Elkies28.K28Z032.datum683.translatedRoot
    Elkies28.K28Z032.datum681.exponent Elkies28.K28Z032.datum682.exponent Elkies28.K28Z032.datum683.exponent
    Elkies28.K28Z032.datum681.root Elkies28.K28Z032.datum682.root Elkies28.K28Z032.datum683.root
    80098 80099 80100
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum681 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum681 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum681 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum682 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum682 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum682 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum683 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum683 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum683 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80100, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147027) =
      [(80098, 2), (80099, 2), (80100, 2)])

/-- Fully split scalar CSR row 147028, above 1022977. -/
theorem row_147028 : ordinaryPi (FullData.A.row (147028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022977) := ⟨Elkies28.K28Z032.datum684.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147028 : Fin 149155) 1022977
    Elkies28.K28Z032.datum684.translatedRoot Elkies28.K28Z032.datum685.translatedRoot Elkies28.K28Z032.datum686.translatedRoot
    Elkies28.K28Z032.datum684.exponent Elkies28.K28Z032.datum685.exponent Elkies28.K28Z032.datum686.exponent
    Elkies28.K28Z032.datum684.root Elkies28.K28Z032.datum685.root Elkies28.K28Z032.datum686.root
    80101 80102 80103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum684 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum684 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum684 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum685 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum685 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum685 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum686 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum686 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum686 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147028) =
      [(80101, 2), (80102, 2), (80103, 2)])

/-- Fully split scalar CSR row 147029, above 1022981. -/
theorem row_147029 : ordinaryPi (FullData.A.row (147029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1022981) := ⟨Elkies28.K28Z032.datum687.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147029 : Fin 149155) 1022981
    Elkies28.K28Z032.datum687.translatedRoot Elkies28.K28Z032.datum688.translatedRoot Elkies28.K28Z032.datum689.translatedRoot
    Elkies28.K28Z032.datum687.exponent Elkies28.K28Z032.datum688.exponent Elkies28.K28Z032.datum689.exponent
    Elkies28.K28Z032.datum687.root Elkies28.K28Z032.datum688.root Elkies28.K28Z032.datum689.root
    80104 80105 80106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum687 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum687 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum687 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum688 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum688 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum688 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum689 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum689 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum689 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147029) =
      [(80104, 2), (80105, 2), (80106, 2)])

/-- Fully split scalar CSR row 147030, above 1023041. -/
theorem row_147030 : ordinaryPi (FullData.A.row (147030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1023041) := ⟨Elkies28.K28Z032.datum691.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147030 : Fin 149155) 1023041
    Elkies28.K28Z032.datum691.translatedRoot Elkies28.K28Z032.datum692.translatedRoot Elkies28.K28Z032.datum693.translatedRoot
    Elkies28.K28Z032.datum691.exponent Elkies28.K28Z032.datum692.exponent Elkies28.K28Z032.datum693.exponent
    Elkies28.K28Z032.datum691.root Elkies28.K28Z032.datum692.root Elkies28.K28Z032.datum693.root
    80108 80109 80110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum691 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum691 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum691 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum692 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum692 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum692 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum693 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum693 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum693 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147030) =
      [(80108, 2), (80109, 2), (80110, 2)])

/-- Fully split scalar CSR row 147031, above 1023101. -/
theorem row_147031 : ordinaryPi (FullData.A.row (147031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1023101) := ⟨Elkies28.K28Z032.datum697.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147031 : Fin 149155) 1023101
    Elkies28.K28Z032.datum697.translatedRoot Elkies28.K28Z032.datum698.translatedRoot Elkies28.K28Z032.datum699.translatedRoot
    Elkies28.K28Z032.datum697.exponent Elkies28.K28Z032.datum698.exponent Elkies28.K28Z032.datum699.exponent
    Elkies28.K28Z032.datum697.root Elkies28.K28Z032.datum698.root Elkies28.K28Z032.datum699.root
    80114 80115 80116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum697 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum697 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum697 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum698 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum698 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum698 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum699 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum699 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum699 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147031) =
      [(80114, 2), (80115, 2), (80116, 2)])

/-- Fully split scalar CSR row 147032, above 1023163. -/
theorem row_147032 : ordinaryPi (FullData.A.row (147032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1023163) := ⟨Elkies28.K28Z032.datum701.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147032 : Fin 149155) 1023163
    Elkies28.K28Z032.datum701.translatedRoot Elkies28.K28Z032.datum702.translatedRoot Elkies28.K28Z032.datum703.translatedRoot
    Elkies28.K28Z032.datum701.exponent Elkies28.K28Z032.datum702.exponent Elkies28.K28Z032.datum703.exponent
    Elkies28.K28Z032.datum701.root Elkies28.K28Z032.datum702.root Elkies28.K28Z032.datum703.root
    80118 80119 80120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum701 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum701 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum701 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum702 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum702 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum702 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum703 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum703 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum703 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147032) =
      [(80118, 2), (80119, 2), (80120, 2)])

/-- Fully split scalar CSR row 147033, above 1023173. -/
theorem row_147033 : ordinaryPi (FullData.A.row (147033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1023173) := ⟨Elkies28.K28Z032.datum705.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147033 : Fin 149155) 1023173
    Elkies28.K28Z032.datum705.translatedRoot Elkies28.K28Z032.datum706.translatedRoot Elkies28.K28Z032.datum707.translatedRoot
    Elkies28.K28Z032.datum705.exponent Elkies28.K28Z032.datum706.exponent Elkies28.K28Z032.datum707.exponent
    Elkies28.K28Z032.datum705.root Elkies28.K28Z032.datum706.root Elkies28.K28Z032.datum707.root
    80122 80123 80124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum705 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum705 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum705 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum706 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum706 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum706 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum707 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum707 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum707 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147033) =
      [(80122, 2), (80123, 2), (80124, 2)])

/-- Fully split scalar CSR row 147034, above 1023203. -/
theorem row_147034 : ordinaryPi (FullData.A.row (147034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1023203) := ⟨Elkies28.K28Z032.datum709.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147034 : Fin 149155) 1023203
    Elkies28.K28Z032.datum709.translatedRoot Elkies28.K28Z032.datum710.translatedRoot Elkies28.K28Z032.datum711.translatedRoot
    Elkies28.K28Z032.datum709.exponent Elkies28.K28Z032.datum710.exponent Elkies28.K28Z032.datum711.exponent
    Elkies28.K28Z032.datum709.root Elkies28.K28Z032.datum710.root Elkies28.K28Z032.datum711.root
    80126 80127 80128
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum709 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum709 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum709 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum710 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum710 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum710 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum711 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum711 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum711 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80128, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147034) =
      [(80126, 2), (80127, 2), (80128, 2)])

/-- Fully split scalar CSR row 147035, above 1023257. -/
theorem row_147035 : ordinaryPi (FullData.A.row (147035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1023257) := ⟨Elkies28.K28Z032.datum712.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147035 : Fin 149155) 1023257
    Elkies28.K28Z032.datum712.translatedRoot Elkies28.K28Z032.datum713.translatedRoot Elkies28.K28Z032.datum714.translatedRoot
    Elkies28.K28Z032.datum712.exponent Elkies28.K28Z032.datum713.exponent Elkies28.K28Z032.datum714.exponent
    Elkies28.K28Z032.datum712.root Elkies28.K28Z032.datum713.root Elkies28.K28Z032.datum714.root
    80129 80130 80131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum712 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum712 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum712 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum713 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum713 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum713 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum714 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum714 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum714 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147035) =
      [(80129, 2), (80130, 2), (80131, 2)])

/-- Fully split scalar CSR row 147036, above 1023311. -/
theorem row_147036 : ordinaryPi (FullData.A.row (147036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1023311) := ⟨Elkies28.K28Z032.datum719.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147036 : Fin 149155) 1023311
    Elkies28.K28Z032.datum719.translatedRoot Elkies28.K28Z032.datum720.translatedRoot Elkies28.K28Z032.datum721.translatedRoot
    Elkies28.K28Z032.datum719.exponent Elkies28.K28Z032.datum720.exponent Elkies28.K28Z032.datum721.exponent
    Elkies28.K28Z032.datum719.root Elkies28.K28Z032.datum720.root Elkies28.K28Z032.datum721.root
    80136 80137 80138
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum719 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum719 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum719 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum720 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum720 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum720 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum721 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum721 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum721 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80138, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147036) =
      [(80136, 2), (80137, 2), (80138, 2)])

/-- Fully split scalar CSR row 147037, above 1023353. -/
theorem row_147037 : ordinaryPi (FullData.A.row (147037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1023353) := ⟨Elkies28.K28Z032.datum725.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147037 : Fin 149155) 1023353
    Elkies28.K28Z032.datum725.translatedRoot Elkies28.K28Z032.datum726.translatedRoot Elkies28.K28Z032.datum727.translatedRoot
    Elkies28.K28Z032.datum725.exponent Elkies28.K28Z032.datum726.exponent Elkies28.K28Z032.datum727.exponent
    Elkies28.K28Z032.datum725.root Elkies28.K28Z032.datum726.root Elkies28.K28Z032.datum727.root
    80142 80143 80144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum725 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum725 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum725 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum726 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum726 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum726 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum727 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum727 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum727 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147037) =
      [(80142, 2), (80143, 2), (80144, 2)])

/-- Fully split scalar CSR row 147038, above 1023367. -/
theorem row_147038 : ordinaryPi (FullData.A.row (147038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1023367) := ⟨Elkies28.K28Z032.datum728.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147038 : Fin 149155) 1023367
    Elkies28.K28Z032.datum728.translatedRoot Elkies28.K28Z032.datum729.translatedRoot Elkies28.K28Z032.datum730.translatedRoot
    Elkies28.K28Z032.datum728.exponent Elkies28.K28Z032.datum729.exponent Elkies28.K28Z032.datum730.exponent
    Elkies28.K28Z032.datum728.root Elkies28.K28Z032.datum729.root Elkies28.K28Z032.datum730.root
    80145 80146 80147
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum728 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum728 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum728 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum729 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum729 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum729 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum730 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum730 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum730 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80147, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147038) =
      [(80145, 2), (80146, 2), (80147, 2)])

/-- Fully split scalar CSR row 147039, above 1023731. -/
theorem row_147039 : ordinaryPi (FullData.A.row (147039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1023731) := ⟨Elkies28.K28Z032.datum743.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147039 : Fin 149155) 1023731
    Elkies28.K28Z032.datum743.translatedRoot Elkies28.K28Z032.datum744.translatedRoot Elkies28.K28Z032.datum745.translatedRoot
    Elkies28.K28Z032.datum743.exponent Elkies28.K28Z032.datum744.exponent Elkies28.K28Z032.datum745.exponent
    Elkies28.K28Z032.datum743.root Elkies28.K28Z032.datum744.root Elkies28.K28Z032.datum745.root
    80160 80161 80162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum743 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum743 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum743 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum744 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum744 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum744 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum745 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum745 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum745 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147039) =
      [(80160, 2), (80161, 2), (80162, 2)])

/-- Fully split scalar CSR row 147040, above 1023751. -/
theorem row_147040 : ordinaryPi (FullData.A.row (147040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1023751) := ⟨Elkies28.K28Z032.datum747.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147040 : Fin 149155) 1023751
    Elkies28.K28Z032.datum747.translatedRoot Elkies28.K28Z032.datum748.translatedRoot Elkies28.K28Z032.datum749.translatedRoot
    Elkies28.K28Z032.datum747.exponent Elkies28.K28Z032.datum748.exponent Elkies28.K28Z032.datum749.exponent
    Elkies28.K28Z032.datum747.root Elkies28.K28Z032.datum748.root Elkies28.K28Z032.datum749.root
    80164 80165 80166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum747 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum747 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum747 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum748 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum748 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum748 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum749 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum749 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum749 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147040) =
      [(80164, 2), (80165, 2), (80166, 2)])

/-- Fully split scalar CSR row 147041, above 1023949. -/
theorem row_147041 : ordinaryPi (FullData.A.row (147041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1023949) := ⟨Elkies28.K28Z032.datum756.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147041 : Fin 149155) 1023949
    Elkies28.K28Z032.datum756.translatedRoot Elkies28.K28Z032.datum757.translatedRoot Elkies28.K28Z032.datum758.translatedRoot
    Elkies28.K28Z032.datum756.exponent Elkies28.K28Z032.datum757.exponent Elkies28.K28Z032.datum758.exponent
    Elkies28.K28Z032.datum756.root Elkies28.K28Z032.datum757.root Elkies28.K28Z032.datum758.root
    80173 80174 80175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum756 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum756 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum756 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum757 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum757 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum757 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum758 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum758 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum758 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147041) =
      [(80173, 2), (80174, 2), (80175, 2)])

/-- Fully split scalar CSR row 147042, above 1024021. -/
theorem row_147042 : ordinaryPi (FullData.A.row (147042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1024021) := ⟨Elkies28.K28Z032.datum761.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147042 : Fin 149155) 1024021
    Elkies28.K28Z032.datum761.translatedRoot Elkies28.K28Z032.datum762.translatedRoot Elkies28.K28Z032.datum763.translatedRoot
    Elkies28.K28Z032.datum761.exponent Elkies28.K28Z032.datum762.exponent Elkies28.K28Z032.datum763.exponent
    Elkies28.K28Z032.datum761.root Elkies28.K28Z032.datum762.root Elkies28.K28Z032.datum763.root
    80178 80179 80180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum761 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum761 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum761 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum762 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum762 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum762 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum763 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum763 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum763 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147042) =
      [(80178, 2), (80179, 2), (80180, 2)])

/-- Fully split scalar CSR row 147043, above 1024103. -/
theorem row_147043 : ordinaryPi (FullData.A.row (147043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1024103) := ⟨Elkies28.K28Z032.datum769.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147043 : Fin 149155) 1024103
    Elkies28.K28Z032.datum769.translatedRoot Elkies28.K28Z032.datum770.translatedRoot Elkies28.K28Z032.datum771.translatedRoot
    Elkies28.K28Z032.datum769.exponent Elkies28.K28Z032.datum770.exponent Elkies28.K28Z032.datum771.exponent
    Elkies28.K28Z032.datum769.root Elkies28.K28Z032.datum770.root Elkies28.K28Z032.datum771.root
    80186 80187 80188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum769 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum769 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum769 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum770 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum770 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum770 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum771 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum771 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum771 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147043) =
      [(80186, 2), (80187, 2), (80188, 2)])

/-- Fully split scalar CSR row 147044, above 1024159. -/
theorem row_147044 : ordinaryPi (FullData.A.row (147044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1024159) := ⟨Elkies28.K28Z032.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147044 : Fin 149155) 1024159
    Elkies28.K28Z032.datum773.translatedRoot Elkies28.K28Z032.datum774.translatedRoot Elkies28.K28Z032.datum775.translatedRoot
    Elkies28.K28Z032.datum773.exponent Elkies28.K28Z032.datum774.exponent Elkies28.K28Z032.datum775.exponent
    Elkies28.K28Z032.datum773.root Elkies28.K28Z032.datum774.root Elkies28.K28Z032.datum775.root
    80190 80191 80192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum773 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum773 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum773 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum774 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum774 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum774 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum775 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum775 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum775 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147044) =
      [(80190, 2), (80191, 2), (80192, 2)])

/-- Fully split scalar CSR row 147045, above 1024277. -/
theorem row_147045 : ordinaryPi (FullData.A.row (147045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1024277) := ⟨Elkies28.K28Z032.datum780.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147045 : Fin 149155) 1024277
    Elkies28.K28Z032.datum780.translatedRoot Elkies28.K28Z032.datum781.translatedRoot Elkies28.K28Z032.datum782.translatedRoot
    Elkies28.K28Z032.datum780.exponent Elkies28.K28Z032.datum781.exponent Elkies28.K28Z032.datum782.exponent
    Elkies28.K28Z032.datum780.root Elkies28.K28Z032.datum781.root Elkies28.K28Z032.datum782.root
    80197 80198 80199
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum780 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum780 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum780 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum781 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum781 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum781 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum782 ∈ Elkies28.K28C400.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum782 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum782 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80199, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147045) =
      [(80197, 2), (80198, 2), (80199, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
