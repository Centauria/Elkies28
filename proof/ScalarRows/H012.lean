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
/-- Fully split scalar CSR row 134846, above 73303. -/
theorem row_134846 : ordinaryPi (FullData.A.row (134846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73303) := ⟨Elkies28.K28R036.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134846 : Fin 149155) 73303
    Elkies28.K28R036.datum006.translatedRoot Elkies28.K28R036.datum007.translatedRoot Elkies28.K28R036.datum008.translatedRoot
    Elkies28.K28R036.datum006.exponent Elkies28.K28R036.datum007.exponent Elkies28.K28R036.datum008.exponent
    Elkies28.K28R036.datum006.root Elkies28.K28R036.datum007.root Elkies28.K28R036.datum008.root
    7223 7224 7225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum006 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum006 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum007 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum007 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum008 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum008 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134846) =
      [(7223, 2), (7224, 2), (7225, 2)])

/-- Fully split scalar CSR row 134847, above 73421. -/
theorem row_134847 : ordinaryPi (FullData.A.row (134847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73421) := ⟨Elkies28.K28R036.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134847 : Fin 149155) 73421
    Elkies28.K28R036.datum015.translatedRoot Elkies28.K28R036.datum016.translatedRoot Elkies28.K28R036.datum017.translatedRoot
    Elkies28.K28R036.datum015.exponent Elkies28.K28R036.datum016.exponent Elkies28.K28R036.datum017.exponent
    Elkies28.K28R036.datum015.root Elkies28.K28R036.datum016.root Elkies28.K28R036.datum017.root
    7232 7233 7234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum015 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum015 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum016 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum016 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum017 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum017 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134847) =
      [(7232, 2), (7233, 2), (7234, 2)])

/-- Fully split scalar CSR row 134848, above 73471. -/
theorem row_134848 : ordinaryPi (FullData.A.row (134848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73471) := ⟨Elkies28.K28R036.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134848 : Fin 149155) 73471
    Elkies28.K28R036.datum020.translatedRoot Elkies28.K28R036.datum021.translatedRoot Elkies28.K28R036.datum022.translatedRoot
    Elkies28.K28R036.datum020.exponent Elkies28.K28R036.datum021.exponent Elkies28.K28R036.datum022.exponent
    Elkies28.K28R036.datum020.root Elkies28.K28R036.datum021.root Elkies28.K28R036.datum022.root
    7237 7238 7239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum020 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum020 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum021 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum021 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum022 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum022 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134848) =
      [(7237, 2), (7238, 2), (7239, 2)])

/-- Fully split scalar CSR row 134849, above 73483. -/
theorem row_134849 : ordinaryPi (FullData.A.row (134849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73483) := ⟨Elkies28.K28R036.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134849 : Fin 149155) 73483
    Elkies28.K28R036.datum023.translatedRoot Elkies28.K28R036.datum024.translatedRoot Elkies28.K28R036.datum025.translatedRoot
    Elkies28.K28R036.datum023.exponent Elkies28.K28R036.datum024.exponent Elkies28.K28R036.datum025.exponent
    Elkies28.K28R036.datum023.root Elkies28.K28R036.datum024.root Elkies28.K28R036.datum025.root
    7240 7241 7242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum023 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum023 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum024 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum024 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum025 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum025 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134849) =
      [(7240, 2), (7241, 2), (7242, 2)])

/-- Fully split scalar CSR row 134850, above 73583. -/
theorem row_134850 : ordinaryPi (FullData.A.row (134850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73583) := ⟨Elkies28.K28R036.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134850 : Fin 149155) 73583
    Elkies28.K28R036.datum028.translatedRoot Elkies28.K28R036.datum029.translatedRoot Elkies28.K28R036.datum030.translatedRoot
    Elkies28.K28R036.datum028.exponent Elkies28.K28R036.datum029.exponent Elkies28.K28R036.datum030.exponent
    Elkies28.K28R036.datum028.root Elkies28.K28R036.datum029.root Elkies28.K28R036.datum030.root
    7245 7246 7247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum028 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum028 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum029 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum029 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum030 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum030 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134850) =
      [(7245, 2), (7246, 2), (7247, 2)])

/-- Fully split scalar CSR row 134851, above 73589. -/
theorem row_134851 : ordinaryPi (FullData.A.row (134851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73589) := ⟨Elkies28.K28R036.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134851 : Fin 149155) 73589
    Elkies28.K28R036.datum031.translatedRoot Elkies28.K28R036.datum032.translatedRoot Elkies28.K28R036.datum033.translatedRoot
    Elkies28.K28R036.datum031.exponent Elkies28.K28R036.datum032.exponent Elkies28.K28R036.datum033.exponent
    Elkies28.K28R036.datum031.root Elkies28.K28R036.datum032.root Elkies28.K28R036.datum033.root
    7248 7249 7250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum031 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum031 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum032 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum032 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum033 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum033 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134851) =
      [(7248, 2), (7249, 2), (7250, 2)])

/-- Fully split scalar CSR row 134852, above 73613. -/
theorem row_134852 : ordinaryPi (FullData.A.row (134852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73613) := ⟨Elkies28.K28R036.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134852 : Fin 149155) 73613
    Elkies28.K28R036.datum036.translatedRoot Elkies28.K28R036.datum037.translatedRoot Elkies28.K28R036.datum038.translatedRoot
    Elkies28.K28R036.datum036.exponent Elkies28.K28R036.datum037.exponent Elkies28.K28R036.datum038.exponent
    Elkies28.K28R036.datum036.root Elkies28.K28R036.datum037.root Elkies28.K28R036.datum038.root
    7253 7254 7255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum036 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum036 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum037 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum037 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum038 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum038 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134852) =
      [(7253, 2), (7254, 2), (7255, 2)])

/-- Fully split scalar CSR row 134853, above 73673. -/
theorem row_134853 : ordinaryPi (FullData.A.row (134853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73673) := ⟨Elkies28.K28R036.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134853 : Fin 149155) 73673
    Elkies28.K28R036.datum041.translatedRoot Elkies28.K28R036.datum042.translatedRoot Elkies28.K28R036.datum043.translatedRoot
    Elkies28.K28R036.datum041.exponent Elkies28.K28R036.datum042.exponent Elkies28.K28R036.datum043.exponent
    Elkies28.K28R036.datum041.root Elkies28.K28R036.datum042.root Elkies28.K28R036.datum043.root
    7258 7259 7260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum041 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum041 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum042 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum042 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum043 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum043 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134853) =
      [(7258, 2), (7259, 2), (7260, 2)])

/-- Fully split scalar CSR row 134854, above 73679. -/
theorem row_134854 : ordinaryPi (FullData.A.row (134854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73679) := ⟨Elkies28.K28R036.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134854 : Fin 149155) 73679
    Elkies28.K28R036.datum044.translatedRoot Elkies28.K28R036.datum045.translatedRoot Elkies28.K28R036.datum046.translatedRoot
    Elkies28.K28R036.datum044.exponent Elkies28.K28R036.datum045.exponent Elkies28.K28R036.datum046.exponent
    Elkies28.K28R036.datum044.root Elkies28.K28R036.datum045.root Elkies28.K28R036.datum046.root
    7261 7262 7263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum044 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum044 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum045 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum045 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum046 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum046 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134854) =
      [(7261, 2), (7262, 2), (7263, 2)])

/-- Fully split scalar CSR row 134855, above 73681. -/
theorem row_134855 : ordinaryPi (FullData.A.row (134855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73681) := ⟨Elkies28.K28R036.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134855 : Fin 149155) 73681
    Elkies28.K28R036.datum047.translatedRoot Elkies28.K28R036.datum048.translatedRoot Elkies28.K28R036.datum049.translatedRoot
    Elkies28.K28R036.datum047.exponent Elkies28.K28R036.datum048.exponent Elkies28.K28R036.datum049.exponent
    Elkies28.K28R036.datum047.root Elkies28.K28R036.datum048.root Elkies28.K28R036.datum049.root
    7264 7265 7266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum047 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum047 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum048 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum048 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum049 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum049 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134855) =
      [(7264, 2), (7265, 2), (7266, 2)])

/-- Fully split scalar CSR row 134856, above 73721. -/
theorem row_134856 : ordinaryPi (FullData.A.row (134856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73721) := ⟨Elkies28.K28R036.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134856 : Fin 149155) 73721
    Elkies28.K28R036.datum051.translatedRoot Elkies28.K28R036.datum052.translatedRoot Elkies28.K28R036.datum053.translatedRoot
    Elkies28.K28R036.datum051.exponent Elkies28.K28R036.datum052.exponent Elkies28.K28R036.datum053.exponent
    Elkies28.K28R036.datum051.root Elkies28.K28R036.datum052.root Elkies28.K28R036.datum053.root
    7268 7269 7270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum051 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum051 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum052 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum052 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum053 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum053 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134856) =
      [(7268, 2), (7269, 2), (7270, 2)])

/-- Fully split scalar CSR row 134857, above 73859. -/
theorem row_134857 : ordinaryPi (FullData.A.row (134857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73859) := ⟨Elkies28.K28R036.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134857 : Fin 149155) 73859
    Elkies28.K28R036.datum061.translatedRoot Elkies28.K28R036.datum062.translatedRoot Elkies28.K28R036.datum063.translatedRoot
    Elkies28.K28R036.datum061.exponent Elkies28.K28R036.datum062.exponent Elkies28.K28R036.datum063.exponent
    Elkies28.K28R036.datum061.root Elkies28.K28R036.datum062.root Elkies28.K28R036.datum063.root
    7278 7279 7280
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum061 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum061 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum062 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum062 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum063 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum063 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7280, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134857) =
      [(7278, 2), (7279, 2), (7280, 2)])

/-- Fully split scalar CSR row 134858, above 73867. -/
theorem row_134858 : ordinaryPi (FullData.A.row (134858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73867) := ⟨Elkies28.K28R036.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134858 : Fin 149155) 73867
    Elkies28.K28R036.datum064.translatedRoot Elkies28.K28R036.datum065.translatedRoot Elkies28.K28R036.datum066.translatedRoot
    Elkies28.K28R036.datum064.exponent Elkies28.K28R036.datum065.exponent Elkies28.K28R036.datum066.exponent
    Elkies28.K28R036.datum064.root Elkies28.K28R036.datum065.root Elkies28.K28R036.datum066.root
    7281 7282 7283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum064 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum064 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum065 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum065 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum066 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum066 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134858) =
      [(7281, 2), (7282, 2), (7283, 2)])

/-- Fully split scalar CSR row 134859, above 73973. -/
theorem row_134859 : ordinaryPi (FullData.A.row (134859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73973) := ⟨Elkies28.K28R036.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134859 : Fin 149155) 73973
    Elkies28.K28R036.datum072.translatedRoot Elkies28.K28R036.datum073.translatedRoot Elkies28.K28R036.datum074.translatedRoot
    Elkies28.K28R036.datum072.exponent Elkies28.K28R036.datum073.exponent Elkies28.K28R036.datum074.exponent
    Elkies28.K28R036.datum072.root Elkies28.K28R036.datum073.root Elkies28.K28R036.datum074.root
    7289 7290 7291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum072 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum072 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum073 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum073 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum074 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum074 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134859) =
      [(7289, 2), (7290, 2), (7291, 2)])

/-- Fully split scalar CSR row 134860, above 74047. -/
theorem row_134860 : ordinaryPi (FullData.A.row (134860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74047) := ⟨Elkies28.K28R036.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134860 : Fin 149155) 74047
    Elkies28.K28R036.datum078.translatedRoot Elkies28.K28R036.datum079.translatedRoot Elkies28.K28R036.datum080.translatedRoot
    Elkies28.K28R036.datum078.exponent Elkies28.K28R036.datum079.exponent Elkies28.K28R036.datum080.exponent
    Elkies28.K28R036.datum078.root Elkies28.K28R036.datum079.root Elkies28.K28R036.datum080.root
    7295 7296 7297
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum078 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum078 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum079 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum079 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum080 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum080 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7297, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134860) =
      [(7295, 2), (7296, 2), (7297, 2)])

/-- Fully split scalar CSR row 134861, above 74093. -/
theorem row_134861 : ordinaryPi (FullData.A.row (134861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74093) := ⟨Elkies28.K28R036.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134861 : Fin 149155) 74093
    Elkies28.K28R036.datum083.translatedRoot Elkies28.K28R036.datum084.translatedRoot Elkies28.K28R036.datum085.translatedRoot
    Elkies28.K28R036.datum083.exponent Elkies28.K28R036.datum084.exponent Elkies28.K28R036.datum085.exponent
    Elkies28.K28R036.datum083.root Elkies28.K28R036.datum084.root Elkies28.K28R036.datum085.root
    7300 7301 7302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum083 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum083 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum084 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum084 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum085 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum085 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134861) =
      [(7300, 2), (7301, 2), (7302, 2)])

/-- Fully split scalar CSR row 134862, above 74131. -/
theorem row_134862 : ordinaryPi (FullData.A.row (134862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74131) := ⟨Elkies28.K28R036.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134862 : Fin 149155) 74131
    Elkies28.K28R036.datum087.translatedRoot Elkies28.K28R036.datum088.translatedRoot Elkies28.K28R036.datum089.translatedRoot
    Elkies28.K28R036.datum087.exponent Elkies28.K28R036.datum088.exponent Elkies28.K28R036.datum089.exponent
    Elkies28.K28R036.datum087.root Elkies28.K28R036.datum088.root Elkies28.K28R036.datum089.root
    7304 7305 7306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum087 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum087 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum088 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum088 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum089 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum089 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134862) =
      [(7304, 2), (7305, 2), (7306, 2)])

/-- Fully split scalar CSR row 134863, above 74177. -/
theorem row_134863 : ordinaryPi (FullData.A.row (134863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74177) := ⟨Elkies28.K28R036.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134863 : Fin 149155) 74177
    Elkies28.K28R036.datum095.translatedRoot Elkies28.K28R036.datum096.translatedRoot Elkies28.K28R036.datum097.translatedRoot
    Elkies28.K28R036.datum095.exponent Elkies28.K28R036.datum096.exponent Elkies28.K28R036.datum097.exponent
    Elkies28.K28R036.datum095.root Elkies28.K28R036.datum096.root Elkies28.K28R036.datum097.root
    7312 7313 7314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum095 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum095 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum096 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum096 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum097 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum097 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134863) =
      [(7312, 2), (7313, 2), (7314, 2)])

/-- Fully split scalar CSR row 134864, above 74197. -/
theorem row_134864 : ordinaryPi (FullData.A.row (134864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74197) := ⟨Elkies28.K28R036.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134864 : Fin 149155) 74197
    Elkies28.K28R036.datum099.translatedRoot Elkies28.K28R036.datum100.translatedRoot Elkies28.K28R036.datum101.translatedRoot
    Elkies28.K28R036.datum099.exponent Elkies28.K28R036.datum100.exponent Elkies28.K28R036.datum101.exponent
    Elkies28.K28R036.datum099.root Elkies28.K28R036.datum100.root Elkies28.K28R036.datum101.root
    7316 7317 7318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum099 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum099 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum100 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum100 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum101 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum101 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134864) =
      [(7316, 2), (7317, 2), (7318, 2)])

/-- Fully split scalar CSR row 134865, above 74363. -/
theorem row_134865 : ordinaryPi (FullData.A.row (134865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74363) := ⟨Elkies28.K28R036.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134865 : Fin 149155) 74363
    Elkies28.K28R036.datum111.translatedRoot Elkies28.K28R036.datum112.translatedRoot Elkies28.K28R036.datum113.translatedRoot
    Elkies28.K28R036.datum111.exponent Elkies28.K28R036.datum112.exponent Elkies28.K28R036.datum113.exponent
    Elkies28.K28R036.datum111.root Elkies28.K28R036.datum112.root Elkies28.K28R036.datum113.root
    7328 7329 7330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum111 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum111 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum112 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum112 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum113 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum113 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134865) =
      [(7328, 2), (7329, 2), (7330, 2)])

/-- Fully split scalar CSR row 134866, above 74383. -/
theorem row_134866 : ordinaryPi (FullData.A.row (134866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74383) := ⟨Elkies28.K28R036.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134866 : Fin 149155) 74383
    Elkies28.K28R036.datum114.translatedRoot Elkies28.K28R036.datum115.translatedRoot Elkies28.K28R036.datum116.translatedRoot
    Elkies28.K28R036.datum114.exponent Elkies28.K28R036.datum115.exponent Elkies28.K28R036.datum116.exponent
    Elkies28.K28R036.datum114.root Elkies28.K28R036.datum115.root Elkies28.K28R036.datum116.root
    7331 7332 7333
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum114 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum114 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum115 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum115 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum116 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum116 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7333, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134866) =
      [(7331, 2), (7332, 2), (7333, 2)])

/-- Fully split scalar CSR row 134867, above 74413. -/
theorem row_134867 : ordinaryPi (FullData.A.row (134867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74413) := ⟨Elkies28.K28R036.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134867 : Fin 149155) 74413
    Elkies28.K28R036.datum118.translatedRoot Elkies28.K28R036.datum119.translatedRoot Elkies28.K28R036.datum120.translatedRoot
    Elkies28.K28R036.datum118.exponent Elkies28.K28R036.datum119.exponent Elkies28.K28R036.datum120.exponent
    Elkies28.K28R036.datum118.root Elkies28.K28R036.datum119.root Elkies28.K28R036.datum120.root
    7335 7336 7337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum118 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum118 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum119 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum119 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum120 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum120 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134867) =
      [(7335, 2), (7336, 2), (7337, 2)])

/-- Fully split scalar CSR row 134868, above 74441. -/
theorem row_134868 : ordinaryPi (FullData.A.row (134868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74441) := ⟨Elkies28.K28R036.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134868 : Fin 149155) 74441
    Elkies28.K28R036.datum122.translatedRoot Elkies28.K28R036.datum123.translatedRoot Elkies28.K28R036.datum124.translatedRoot
    Elkies28.K28R036.datum122.exponent Elkies28.K28R036.datum123.exponent Elkies28.K28R036.datum124.exponent
    Elkies28.K28R036.datum122.root Elkies28.K28R036.datum123.root Elkies28.K28R036.datum124.root
    7339 7340 7341
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum122 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum122 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum123 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum123 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum124 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum124 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7341, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134868) =
      [(7339, 2), (7340, 2), (7341, 2)])

/-- Fully split scalar CSR row 134869, above 74449. -/
theorem row_134869 : ordinaryPi (FullData.A.row (134869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74449) := ⟨Elkies28.K28R036.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134869 : Fin 149155) 74449
    Elkies28.K28R036.datum125.translatedRoot Elkies28.K28R036.datum126.translatedRoot Elkies28.K28R036.datum127.translatedRoot
    Elkies28.K28R036.datum125.exponent Elkies28.K28R036.datum126.exponent Elkies28.K28R036.datum127.exponent
    Elkies28.K28R036.datum125.root Elkies28.K28R036.datum126.root Elkies28.K28R036.datum127.root
    7342 7343 7344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum125 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum125 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum126 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum126 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum127 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum127 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134869) =
      [(7342, 2), (7343, 2), (7344, 2)])

/-- Fully split scalar CSR row 134870, above 74471. -/
theorem row_134870 : ordinaryPi (FullData.A.row (134870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74471) := ⟨Elkies28.K28R036.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134870 : Fin 149155) 74471
    Elkies28.K28R036.datum129.translatedRoot Elkies28.K28R036.datum130.translatedRoot Elkies28.K28R036.datum131.translatedRoot
    Elkies28.K28R036.datum129.exponent Elkies28.K28R036.datum130.exponent Elkies28.K28R036.datum131.exponent
    Elkies28.K28R036.datum129.root Elkies28.K28R036.datum130.root Elkies28.K28R036.datum131.root
    7346 7347 7348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum129 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum129 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum130 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum130 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum131 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum131 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134870) =
      [(7346, 2), (7347, 2), (7348, 2)])

/-- Fully split scalar CSR row 134871, above 74531. -/
theorem row_134871 : ordinaryPi (FullData.A.row (134871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74531) := ⟨Elkies28.K28R036.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134871 : Fin 149155) 74531
    Elkies28.K28R036.datum134.translatedRoot Elkies28.K28R036.datum135.translatedRoot Elkies28.K28R036.datum136.translatedRoot
    Elkies28.K28R036.datum134.exponent Elkies28.K28R036.datum135.exponent Elkies28.K28R036.datum136.exponent
    Elkies28.K28R036.datum134.root Elkies28.K28R036.datum135.root Elkies28.K28R036.datum136.root
    7351 7352 7353
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum134 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum134 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum135 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum135 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum136 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum136 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7353, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134871) =
      [(7351, 2), (7352, 2), (7353, 2)])

/-- Fully split scalar CSR row 134872, above 74707. -/
theorem row_134872 : ordinaryPi (FullData.A.row (134872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74707) := ⟨Elkies28.K28R036.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134872 : Fin 149155) 74707
    Elkies28.K28R036.datum146.translatedRoot Elkies28.K28R036.datum147.translatedRoot Elkies28.K28R036.datum148.translatedRoot
    Elkies28.K28R036.datum146.exponent Elkies28.K28R036.datum147.exponent Elkies28.K28R036.datum148.exponent
    Elkies28.K28R036.datum146.root Elkies28.K28R036.datum147.root Elkies28.K28R036.datum148.root
    7363 7364 7365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum146 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum146 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum147 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum147 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum148 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum148 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134872) =
      [(7363, 2), (7364, 2), (7365, 2)])

/-- Fully split scalar CSR row 134873, above 74731. -/
theorem row_134873 : ordinaryPi (FullData.A.row (134873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74731) := ⟨Elkies28.K28R036.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134873 : Fin 149155) 74731
    Elkies28.K28R036.datum151.translatedRoot Elkies28.K28R036.datum152.translatedRoot Elkies28.K28R036.datum153.translatedRoot
    Elkies28.K28R036.datum151.exponent Elkies28.K28R036.datum152.exponent Elkies28.K28R036.datum153.exponent
    Elkies28.K28R036.datum151.root Elkies28.K28R036.datum152.root Elkies28.K28R036.datum153.root
    7368 7369 7370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum151 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum151 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum152 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum152 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum153 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum153 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134873) =
      [(7368, 2), (7369, 2), (7370, 2)])

/-- Fully split scalar CSR row 134874, above 74759. -/
theorem row_134874 : ordinaryPi (FullData.A.row (134874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74759) := ⟨Elkies28.K28R036.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134874 : Fin 149155) 74759
    Elkies28.K28R036.datum155.translatedRoot Elkies28.K28R036.datum156.translatedRoot Elkies28.K28R036.datum157.translatedRoot
    Elkies28.K28R036.datum155.exponent Elkies28.K28R036.datum156.exponent Elkies28.K28R036.datum157.exponent
    Elkies28.K28R036.datum155.root Elkies28.K28R036.datum156.root Elkies28.K28R036.datum157.root
    7372 7373 7374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum155 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum155 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum156 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum156 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum157 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum157 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134874) =
      [(7372, 2), (7373, 2), (7374, 2)])

/-- Fully split scalar CSR row 134875, above 74779. -/
theorem row_134875 : ordinaryPi (FullData.A.row (134875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74779) := ⟨Elkies28.K28R036.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134875 : Fin 149155) 74779
    Elkies28.K28R036.datum159.translatedRoot Elkies28.K28R036.datum160.translatedRoot Elkies28.K28R036.datum161.translatedRoot
    Elkies28.K28R036.datum159.exponent Elkies28.K28R036.datum160.exponent Elkies28.K28R036.datum161.exponent
    Elkies28.K28R036.datum159.root Elkies28.K28R036.datum160.root Elkies28.K28R036.datum161.root
    7376 7377 7378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum159 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum159 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum160 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum160 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum161 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum161 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134875) =
      [(7376, 2), (7377, 2), (7378, 2)])

/-- Fully split scalar CSR row 134876, above 74821. -/
theorem row_134876 : ordinaryPi (FullData.A.row (134876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74821) := ⟨Elkies28.K28R036.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134876 : Fin 149155) 74821
    Elkies28.K28R036.datum162.translatedRoot Elkies28.K28R036.datum163.translatedRoot Elkies28.K28R036.datum164.translatedRoot
    Elkies28.K28R036.datum162.exponent Elkies28.K28R036.datum163.exponent Elkies28.K28R036.datum164.exponent
    Elkies28.K28R036.datum162.root Elkies28.K28R036.datum163.root Elkies28.K28R036.datum164.root
    7379 7380 7381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum162 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum162 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum163 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum163 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum164 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum164 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134876) =
      [(7379, 2), (7380, 2), (7381, 2)])

/-- Fully split scalar CSR row 134877, above 74873. -/
theorem row_134877 : ordinaryPi (FullData.A.row (134877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74873) := ⟨Elkies28.K28R036.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134877 : Fin 149155) 74873
    Elkies28.K28R036.datum167.translatedRoot Elkies28.K28R036.datum168.translatedRoot Elkies28.K28R036.datum169.translatedRoot
    Elkies28.K28R036.datum167.exponent Elkies28.K28R036.datum168.exponent Elkies28.K28R036.datum169.exponent
    Elkies28.K28R036.datum167.root Elkies28.K28R036.datum168.root Elkies28.K28R036.datum169.root
    7384 7385 7386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum167 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum167 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum168 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum168 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum169 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum169 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134877) =
      [(7384, 2), (7385, 2), (7386, 2)])

/-- Fully split scalar CSR row 134878, above 74941. -/
theorem row_134878 : ordinaryPi (FullData.A.row (134878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 74941) := ⟨Elkies28.K28R036.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134878 : Fin 149155) 74941
    Elkies28.K28R036.datum174.translatedRoot Elkies28.K28R036.datum175.translatedRoot Elkies28.K28R036.datum176.translatedRoot
    Elkies28.K28R036.datum174.exponent Elkies28.K28R036.datum175.exponent Elkies28.K28R036.datum176.exponent
    Elkies28.K28R036.datum174.root Elkies28.K28R036.datum175.root Elkies28.K28R036.datum176.root
    7391 7392 7393
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum174 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum174 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum175 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum175 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum176 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum176 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7393, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134878) =
      [(7391, 2), (7392, 2), (7393, 2)])

/-- Fully split scalar CSR row 134879, above 75037. -/
theorem row_134879 : ordinaryPi (FullData.A.row (134879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75037) := ⟨Elkies28.K28R036.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134879 : Fin 149155) 75037
    Elkies28.K28R036.datum181.translatedRoot Elkies28.K28R036.datum182.translatedRoot Elkies28.K28R036.datum183.translatedRoot
    Elkies28.K28R036.datum181.exponent Elkies28.K28R036.datum182.exponent Elkies28.K28R036.datum183.exponent
    Elkies28.K28R036.datum181.root Elkies28.K28R036.datum182.root Elkies28.K28R036.datum183.root
    7398 7399 7400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum181 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum181 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum182 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum182 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum183 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum183 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134879) =
      [(7398, 2), (7399, 2), (7400, 2)])

/-- Fully split scalar CSR row 134880, above 75079. -/
theorem row_134880 : ordinaryPi (FullData.A.row (134880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75079) := ⟨Elkies28.K28R036.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134880 : Fin 149155) 75079
    Elkies28.K28R036.datum185.translatedRoot Elkies28.K28R036.datum186.translatedRoot Elkies28.K28R036.datum187.translatedRoot
    Elkies28.K28R036.datum185.exponent Elkies28.K28R036.datum186.exponent Elkies28.K28R036.datum187.exponent
    Elkies28.K28R036.datum185.root Elkies28.K28R036.datum186.root Elkies28.K28R036.datum187.root
    7402 7403 7404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum185 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum185 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum186 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum186 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum187 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum187 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134880) =
      [(7402, 2), (7403, 2), (7404, 2)])

/-- Fully split scalar CSR row 134881, above 75161. -/
theorem row_134881 : ordinaryPi (FullData.A.row (134881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75161) := ⟨Elkies28.K28R036.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134881 : Fin 149155) 75161
    Elkies28.K28R036.datum190.translatedRoot Elkies28.K28R036.datum191.translatedRoot Elkies28.K28R036.datum192.translatedRoot
    Elkies28.K28R036.datum190.exponent Elkies28.K28R036.datum191.exponent Elkies28.K28R036.datum192.exponent
    Elkies28.K28R036.datum190.root Elkies28.K28R036.datum191.root Elkies28.K28R036.datum192.root
    7407 7408 7409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum190 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum190 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum191 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum191 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum192 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum192 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134881) =
      [(7407, 2), (7408, 2), (7409, 2)])

/-- Fully split scalar CSR row 134882, above 75169. -/
theorem row_134882 : ordinaryPi (FullData.A.row (134882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75169) := ⟨Elkies28.K28R036.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134882 : Fin 149155) 75169
    Elkies28.K28R036.datum194.translatedRoot Elkies28.K28R036.datum195.translatedRoot Elkies28.K28R036.datum196.translatedRoot
    Elkies28.K28R036.datum194.exponent Elkies28.K28R036.datum195.exponent Elkies28.K28R036.datum196.exponent
    Elkies28.K28R036.datum194.root Elkies28.K28R036.datum195.root Elkies28.K28R036.datum196.root
    7411 7412 7413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum194 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum194 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum195 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum195 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum196 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum196 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134882) =
      [(7411, 2), (7412, 2), (7413, 2)])

/-- Fully split scalar CSR row 134883, above 75209. -/
theorem row_134883 : ordinaryPi (FullData.A.row (134883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75209) := ⟨Elkies28.K28R036.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134883 : Fin 149155) 75209
    Elkies28.K28R036.datum199.translatedRoot Elkies28.K28R037.datum000.translatedRoot Elkies28.K28R037.datum001.translatedRoot
    Elkies28.K28R036.datum199.exponent Elkies28.K28R037.datum000.exponent Elkies28.K28R037.datum001.exponent
    Elkies28.K28R036.datum199.root Elkies28.K28R037.datum000.root Elkies28.K28R037.datum001.root
    7416 7417 7418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum199 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum199 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R036.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R036.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum000 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum000 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum001 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum001 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134883) =
      [(7416, 2), (7417, 2), (7418, 2)])

/-- Fully split scalar CSR row 134884, above 75323. -/
theorem row_134884 : ordinaryPi (FullData.A.row (134884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75323) := ⟨Elkies28.K28R037.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134884 : Fin 149155) 75323
    Elkies28.K28R037.datum008.translatedRoot Elkies28.K28R037.datum009.translatedRoot Elkies28.K28R037.datum010.translatedRoot
    Elkies28.K28R037.datum008.exponent Elkies28.K28R037.datum009.exponent Elkies28.K28R037.datum010.exponent
    Elkies28.K28R037.datum008.root Elkies28.K28R037.datum009.root Elkies28.K28R037.datum010.root
    7425 7426 7427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum008 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum008 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum009 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum009 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum010 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum010 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134884) =
      [(7425, 2), (7426, 2), (7427, 2)])

/-- Fully split scalar CSR row 134885, above 75403. -/
theorem row_134885 : ordinaryPi (FullData.A.row (134885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75403) := ⟨Elkies28.K28R037.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134885 : Fin 149155) 75403
    Elkies28.K28R037.datum017.translatedRoot Elkies28.K28R037.datum018.translatedRoot Elkies28.K28R037.datum019.translatedRoot
    Elkies28.K28R037.datum017.exponent Elkies28.K28R037.datum018.exponent Elkies28.K28R037.datum019.exponent
    Elkies28.K28R037.datum017.root Elkies28.K28R037.datum018.root Elkies28.K28R037.datum019.root
    7434 7435 7436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum017 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum017 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum018 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum018 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum019 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum019 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134885) =
      [(7434, 2), (7435, 2), (7436, 2)])

/-- Fully split scalar CSR row 134886, above 75431. -/
theorem row_134886 : ordinaryPi (FullData.A.row (134886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75431) := ⟨Elkies28.K28R037.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134886 : Fin 149155) 75431
    Elkies28.K28R037.datum020.translatedRoot Elkies28.K28R037.datum021.translatedRoot Elkies28.K28R037.datum022.translatedRoot
    Elkies28.K28R037.datum020.exponent Elkies28.K28R037.datum021.exponent Elkies28.K28R037.datum022.exponent
    Elkies28.K28R037.datum020.root Elkies28.K28R037.datum021.root Elkies28.K28R037.datum022.root
    7437 7438 7439
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum020 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum020 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum021 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum021 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum022 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum022 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7439, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134886) =
      [(7437, 2), (7438, 2), (7439, 2)])

/-- Fully split scalar CSR row 134887, above 75437. -/
theorem row_134887 : ordinaryPi (FullData.A.row (134887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75437) := ⟨Elkies28.K28R037.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134887 : Fin 149155) 75437
    Elkies28.K28R037.datum023.translatedRoot Elkies28.K28R037.datum024.translatedRoot Elkies28.K28R037.datum025.translatedRoot
    Elkies28.K28R037.datum023.exponent Elkies28.K28R037.datum024.exponent Elkies28.K28R037.datum025.exponent
    Elkies28.K28R037.datum023.root Elkies28.K28R037.datum024.root Elkies28.K28R037.datum025.root
    7440 7441 7442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum023 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum023 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum024 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum024 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum025 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum025 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134887) =
      [(7440, 2), (7441, 2), (7442, 2)])

/-- Fully split scalar CSR row 134888, above 75503. -/
theorem row_134888 : ordinaryPi (FullData.A.row (134888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75503) := ⟨Elkies28.K28R037.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134888 : Fin 149155) 75503
    Elkies28.K28R037.datum026.translatedRoot Elkies28.K28R037.datum027.translatedRoot Elkies28.K28R037.datum028.translatedRoot
    Elkies28.K28R037.datum026.exponent Elkies28.K28R037.datum027.exponent Elkies28.K28R037.datum028.exponent
    Elkies28.K28R037.datum026.root Elkies28.K28R037.datum027.root Elkies28.K28R037.datum028.root
    7443 7444 7445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum026 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum026 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum027 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum027 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum028 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum028 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134888) =
      [(7443, 2), (7444, 2), (7445, 2)])

/-- Fully split scalar CSR row 134889, above 75553. -/
theorem row_134889 : ordinaryPi (FullData.A.row (134889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75553) := ⟨Elkies28.K28R037.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134889 : Fin 149155) 75553
    Elkies28.K28R037.datum032.translatedRoot Elkies28.K28R037.datum033.translatedRoot Elkies28.K28R037.datum034.translatedRoot
    Elkies28.K28R037.datum032.exponent Elkies28.K28R037.datum033.exponent Elkies28.K28R037.datum034.exponent
    Elkies28.K28R037.datum032.root Elkies28.K28R037.datum033.root Elkies28.K28R037.datum034.root
    7449 7450 7451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum032 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum032 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum033 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum033 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum034 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum034 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134889) =
      [(7449, 2), (7450, 2), (7451, 2)])

/-- Fully split scalar CSR row 134890, above 75659. -/
theorem row_134890 : ordinaryPi (FullData.A.row (134890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75659) := ⟨Elkies28.K28R037.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134890 : Fin 149155) 75659
    Elkies28.K28R037.datum041.translatedRoot Elkies28.K28R037.datum042.translatedRoot Elkies28.K28R037.datum043.translatedRoot
    Elkies28.K28R037.datum041.exponent Elkies28.K28R037.datum042.exponent Elkies28.K28R037.datum043.exponent
    Elkies28.K28R037.datum041.root Elkies28.K28R037.datum042.root Elkies28.K28R037.datum043.root
    7458 7459 7460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum041 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum041 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum042 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum042 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum043 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum043 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134890) =
      [(7458, 2), (7459, 2), (7460, 2)])

/-- Fully split scalar CSR row 134891, above 75707. -/
theorem row_134891 : ordinaryPi (FullData.A.row (134891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75707) := ⟨Elkies28.K28R037.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134891 : Fin 149155) 75707
    Elkies28.K28R037.datum046.translatedRoot Elkies28.K28R037.datum047.translatedRoot Elkies28.K28R037.datum048.translatedRoot
    Elkies28.K28R037.datum046.exponent Elkies28.K28R037.datum047.exponent Elkies28.K28R037.datum048.exponent
    Elkies28.K28R037.datum046.root Elkies28.K28R037.datum047.root Elkies28.K28R037.datum048.root
    7463 7464 7465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum046 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum046 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum047 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum047 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum048 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum048 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134891) =
      [(7463, 2), (7464, 2), (7465, 2)])

/-- Fully split scalar CSR row 134892, above 75721. -/
theorem row_134892 : ordinaryPi (FullData.A.row (134892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75721) := ⟨Elkies28.K28R037.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134892 : Fin 149155) 75721
    Elkies28.K28R037.datum050.translatedRoot Elkies28.K28R037.datum051.translatedRoot Elkies28.K28R037.datum052.translatedRoot
    Elkies28.K28R037.datum050.exponent Elkies28.K28R037.datum051.exponent Elkies28.K28R037.datum052.exponent
    Elkies28.K28R037.datum050.root Elkies28.K28R037.datum051.root Elkies28.K28R037.datum052.root
    7467 7468 7469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum050 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum050 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum051 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum051 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum052 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum052 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134892) =
      [(7467, 2), (7468, 2), (7469, 2)])

/-- Fully split scalar CSR row 134893, above 75821. -/
theorem row_134893 : ordinaryPi (FullData.A.row (134893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75821) := ⟨Elkies28.K28R037.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134893 : Fin 149155) 75821
    Elkies28.K28R037.datum061.translatedRoot Elkies28.K28R037.datum062.translatedRoot Elkies28.K28R037.datum063.translatedRoot
    Elkies28.K28R037.datum061.exponent Elkies28.K28R037.datum062.exponent Elkies28.K28R037.datum063.exponent
    Elkies28.K28R037.datum061.root Elkies28.K28R037.datum062.root Elkies28.K28R037.datum063.root
    7478 7479 7480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum061 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum061 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum062 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum062 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum063 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum063 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134893) =
      [(7478, 2), (7479, 2), (7480, 2)])

/-- Fully split scalar CSR row 134894, above 75913. -/
theorem row_134894 : ordinaryPi (FullData.A.row (134894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75913) := ⟨Elkies28.K28R037.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134894 : Fin 149155) 75913
    Elkies28.K28R037.datum067.translatedRoot Elkies28.K28R037.datum068.translatedRoot Elkies28.K28R037.datum069.translatedRoot
    Elkies28.K28R037.datum067.exponent Elkies28.K28R037.datum068.exponent Elkies28.K28R037.datum069.exponent
    Elkies28.K28R037.datum067.root Elkies28.K28R037.datum068.root Elkies28.K28R037.datum069.root
    7484 7485 7486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum067 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum067 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum068 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum068 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum069 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum069 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134894) =
      [(7484, 2), (7485, 2), (7486, 2)])

/-- Fully split scalar CSR row 134895, above 75989. -/
theorem row_134895 : ordinaryPi (FullData.A.row (134895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 75989) := ⟨Elkies28.K28R037.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134895 : Fin 149155) 75989
    Elkies28.K28R037.datum071.translatedRoot Elkies28.K28R037.datum072.translatedRoot Elkies28.K28R037.datum073.translatedRoot
    Elkies28.K28R037.datum071.exponent Elkies28.K28R037.datum072.exponent Elkies28.K28R037.datum073.exponent
    Elkies28.K28R037.datum071.root Elkies28.K28R037.datum072.root Elkies28.K28R037.datum073.root
    7488 7489 7490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum071 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum071 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum072 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum072 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum073 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum073 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134895) =
      [(7488, 2), (7489, 2), (7490, 2)])

/-- Fully split scalar CSR row 134896, above 76001. -/
theorem row_134896 : ordinaryPi (FullData.A.row (134896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 76001) := ⟨Elkies28.K28R037.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134896 : Fin 149155) 76001
    Elkies28.K28R037.datum075.translatedRoot Elkies28.K28R037.datum076.translatedRoot Elkies28.K28R037.datum077.translatedRoot
    Elkies28.K28R037.datum075.exponent Elkies28.K28R037.datum076.exponent Elkies28.K28R037.datum077.exponent
    Elkies28.K28R037.datum075.root Elkies28.K28R037.datum076.root Elkies28.K28R037.datum077.root
    7492 7493 7494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum075 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum075 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum076 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum076 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum077 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum077 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134896) =
      [(7492, 2), (7493, 2), (7494, 2)])

/-- Fully split scalar CSR row 134897, above 76079. -/
theorem row_134897 : ordinaryPi (FullData.A.row (134897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 76079) := ⟨Elkies28.K28R037.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134897 : Fin 149155) 76079
    Elkies28.K28R037.datum079.translatedRoot Elkies28.K28R037.datum080.translatedRoot Elkies28.K28R037.datum081.translatedRoot
    Elkies28.K28R037.datum079.exponent Elkies28.K28R037.datum080.exponent Elkies28.K28R037.datum081.exponent
    Elkies28.K28R037.datum079.root Elkies28.K28R037.datum080.root Elkies28.K28R037.datum081.root
    7496 7497 7498
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum079 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum079 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum080 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum080 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum081 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum081 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7498, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134897) =
      [(7496, 2), (7497, 2), (7498, 2)])

/-- Fully split scalar CSR row 134898, above 76099. -/
theorem row_134898 : ordinaryPi (FullData.A.row (134898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 76099) := ⟨Elkies28.K28R037.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134898 : Fin 149155) 76099
    Elkies28.K28R037.datum083.translatedRoot Elkies28.K28R037.datum084.translatedRoot Elkies28.K28R037.datum085.translatedRoot
    Elkies28.K28R037.datum083.exponent Elkies28.K28R037.datum084.exponent Elkies28.K28R037.datum085.exponent
    Elkies28.K28R037.datum083.root Elkies28.K28R037.datum084.root Elkies28.K28R037.datum085.root
    7500 7501 7502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum083 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum083 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum084 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum084 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum085 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum085 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134898) =
      [(7500, 2), (7501, 2), (7502, 2)])

/-- Fully split scalar CSR row 134899, above 76157. -/
theorem row_134899 : ordinaryPi (FullData.A.row (134899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 76157) := ⟨Elkies28.K28R037.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134899 : Fin 149155) 76157
    Elkies28.K28R037.datum089.translatedRoot Elkies28.K28R037.datum090.translatedRoot Elkies28.K28R037.datum091.translatedRoot
    Elkies28.K28R037.datum089.exponent Elkies28.K28R037.datum090.exponent Elkies28.K28R037.datum091.exponent
    Elkies28.K28R037.datum089.root Elkies28.K28R037.datum090.root Elkies28.K28R037.datum091.root
    7506 7507 7508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum089 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum089 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum090 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum090 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum091 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum091 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134899) =
      [(7506, 2), (7507, 2), (7508, 2)])

/-- Fully split scalar CSR row 134900, above 76259. -/
theorem row_134900 : ordinaryPi (FullData.A.row (134900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 76259) := ⟨Elkies28.K28R037.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134900 : Fin 149155) 76259
    Elkies28.K28R037.datum097.translatedRoot Elkies28.K28R037.datum098.translatedRoot Elkies28.K28R037.datum099.translatedRoot
    Elkies28.K28R037.datum097.exponent Elkies28.K28R037.datum098.exponent Elkies28.K28R037.datum099.exponent
    Elkies28.K28R037.datum097.root Elkies28.K28R037.datum098.root Elkies28.K28R037.datum099.root
    7514 7515 7516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum097 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum097 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum098 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum098 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum099 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum099 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134900) =
      [(7514, 2), (7515, 2), (7516, 2)])

/-- Fully split scalar CSR row 134901, above 76261. -/
theorem row_134901 : ordinaryPi (FullData.A.row (134901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 76261) := ⟨Elkies28.K28R037.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134901 : Fin 149155) 76261
    Elkies28.K28R037.datum100.translatedRoot Elkies28.K28R037.datum101.translatedRoot Elkies28.K28R037.datum102.translatedRoot
    Elkies28.K28R037.datum100.exponent Elkies28.K28R037.datum101.exponent Elkies28.K28R037.datum102.exponent
    Elkies28.K28R037.datum100.root Elkies28.K28R037.datum101.root Elkies28.K28R037.datum102.root
    7517 7518 7519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum100 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum100 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum101 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum101 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum102 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum102 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134901) =
      [(7517, 2), (7518, 2), (7519, 2)])

/-- Fully split scalar CSR row 134902, above 76403. -/
theorem row_134902 : ordinaryPi (FullData.A.row (134902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 76403) := ⟨Elkies28.K28R037.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134902 : Fin 149155) 76403
    Elkies28.K28R037.datum111.translatedRoot Elkies28.K28R037.datum112.translatedRoot Elkies28.K28R037.datum113.translatedRoot
    Elkies28.K28R037.datum111.exponent Elkies28.K28R037.datum112.exponent Elkies28.K28R037.datum113.exponent
    Elkies28.K28R037.datum111.root Elkies28.K28R037.datum112.root Elkies28.K28R037.datum113.root
    7528 7529 7530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum111 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum111 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum112 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum112 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum113 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum113 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134902) =
      [(7528, 2), (7529, 2), (7530, 2)])

/-- Fully split scalar CSR row 134903, above 76481. -/
theorem row_134903 : ordinaryPi (FullData.A.row (134903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 76481) := ⟨Elkies28.K28R037.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134903 : Fin 149155) 76481
    Elkies28.K28R037.datum118.translatedRoot Elkies28.K28R037.datum119.translatedRoot Elkies28.K28R037.datum120.translatedRoot
    Elkies28.K28R037.datum118.exponent Elkies28.K28R037.datum119.exponent Elkies28.K28R037.datum120.exponent
    Elkies28.K28R037.datum118.root Elkies28.K28R037.datum119.root Elkies28.K28R037.datum120.root
    7535 7536 7537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum118 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum118 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum119 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum119 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum120 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum120 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134903) =
      [(7535, 2), (7536, 2), (7537, 2)])

/-- Fully split scalar CSR row 134904, above 76757. -/
theorem row_134904 : ordinaryPi (FullData.A.row (134904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 76757) := ⟨Elkies28.K28R037.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134904 : Fin 149155) 76757
    Elkies28.K28R037.datum132.translatedRoot Elkies28.K28R037.datum133.translatedRoot Elkies28.K28R037.datum134.translatedRoot
    Elkies28.K28R037.datum132.exponent Elkies28.K28R037.datum133.exponent Elkies28.K28R037.datum134.exponent
    Elkies28.K28R037.datum132.root Elkies28.K28R037.datum133.root Elkies28.K28R037.datum134.root
    7549 7550 7551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum132 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum132 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum133 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum133 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum134 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum134 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134904) =
      [(7549, 2), (7550, 2), (7551, 2)])

/-- Fully split scalar CSR row 134905, above 76847. -/
theorem row_134905 : ordinaryPi (FullData.A.row (134905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 76847) := ⟨Elkies28.K28R037.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134905 : Fin 149155) 76847
    Elkies28.K28R037.datum139.translatedRoot Elkies28.K28R037.datum140.translatedRoot Elkies28.K28R037.datum141.translatedRoot
    Elkies28.K28R037.datum139.exponent Elkies28.K28R037.datum140.exponent Elkies28.K28R037.datum141.exponent
    Elkies28.K28R037.datum139.root Elkies28.K28R037.datum140.root Elkies28.K28R037.datum141.root
    7556 7557 7558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum139 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum139 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum140 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum140 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum141 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum141 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134905) =
      [(7556, 2), (7557, 2), (7558, 2)])

/-- Fully split scalar CSR row 134906, above 77003. -/
theorem row_134906 : ordinaryPi (FullData.A.row (134906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77003) := ⟨Elkies28.K28R037.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134906 : Fin 149155) 77003
    Elkies28.K28R037.datum147.translatedRoot Elkies28.K28R037.datum148.translatedRoot Elkies28.K28R037.datum149.translatedRoot
    Elkies28.K28R037.datum147.exponent Elkies28.K28R037.datum148.exponent Elkies28.K28R037.datum149.exponent
    Elkies28.K28R037.datum147.root Elkies28.K28R037.datum148.root Elkies28.K28R037.datum149.root
    7564 7565 7566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum147 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum147 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum148 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum148 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum149 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum149 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134906) =
      [(7564, 2), (7565, 2), (7566, 2)])

/-- Fully split scalar CSR row 134907, above 77081. -/
theorem row_134907 : ordinaryPi (FullData.A.row (134907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77081) := ⟨Elkies28.K28R037.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134907 : Fin 149155) 77081
    Elkies28.K28R037.datum154.translatedRoot Elkies28.K28R037.datum155.translatedRoot Elkies28.K28R037.datum156.translatedRoot
    Elkies28.K28R037.datum154.exponent Elkies28.K28R037.datum155.exponent Elkies28.K28R037.datum156.exponent
    Elkies28.K28R037.datum154.root Elkies28.K28R037.datum155.root Elkies28.K28R037.datum156.root
    7571 7572 7573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum154 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum154 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum155 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum155 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum156 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum156 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134907) =
      [(7571, 2), (7572, 2), (7573, 2)])

/-- Fully split scalar CSR row 134908, above 77101. -/
theorem row_134908 : ordinaryPi (FullData.A.row (134908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77101) := ⟨Elkies28.K28R037.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134908 : Fin 149155) 77101
    Elkies28.K28R037.datum157.translatedRoot Elkies28.K28R037.datum158.translatedRoot Elkies28.K28R037.datum159.translatedRoot
    Elkies28.K28R037.datum157.exponent Elkies28.K28R037.datum158.exponent Elkies28.K28R037.datum159.exponent
    Elkies28.K28R037.datum157.root Elkies28.K28R037.datum158.root Elkies28.K28R037.datum159.root
    7574 7575 7576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum157 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum157 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum158 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum158 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum159 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum159 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134908) =
      [(7574, 2), (7575, 2), (7576, 2)])

/-- Fully split scalar CSR row 134909, above 77141. -/
theorem row_134909 : ordinaryPi (FullData.A.row (134909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77141) := ⟨Elkies28.K28R037.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134909 : Fin 149155) 77141
    Elkies28.K28R037.datum161.translatedRoot Elkies28.K28R037.datum162.translatedRoot Elkies28.K28R037.datum163.translatedRoot
    Elkies28.K28R037.datum161.exponent Elkies28.K28R037.datum162.exponent Elkies28.K28R037.datum163.exponent
    Elkies28.K28R037.datum161.root Elkies28.K28R037.datum162.root Elkies28.K28R037.datum163.root
    7578 7579 7580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum161 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum161 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum162 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum162 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum163 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum163 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134909) =
      [(7578, 2), (7579, 2), (7580, 2)])

/-- Fully split scalar CSR row 134910, above 77213. -/
theorem row_134910 : ordinaryPi (FullData.A.row (134910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77213) := ⟨Elkies28.K28R037.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134910 : Fin 149155) 77213
    Elkies28.K28R037.datum169.translatedRoot Elkies28.K28R037.datum170.translatedRoot Elkies28.K28R037.datum171.translatedRoot
    Elkies28.K28R037.datum169.exponent Elkies28.K28R037.datum170.exponent Elkies28.K28R037.datum171.exponent
    Elkies28.K28R037.datum169.root Elkies28.K28R037.datum170.root Elkies28.K28R037.datum171.root
    7586 7587 7588
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum169 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum169 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum170 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum170 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum171 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum171 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7588, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134910) =
      [(7586, 2), (7587, 2), (7588, 2)])

/-- Fully split scalar CSR row 134911, above 77243. -/
theorem row_134911 : ordinaryPi (FullData.A.row (134911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77243) := ⟨Elkies28.K28R037.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134911 : Fin 149155) 77243
    Elkies28.K28R037.datum174.translatedRoot Elkies28.K28R037.datum175.translatedRoot Elkies28.K28R037.datum176.translatedRoot
    Elkies28.K28R037.datum174.exponent Elkies28.K28R037.datum175.exponent Elkies28.K28R037.datum176.exponent
    Elkies28.K28R037.datum174.root Elkies28.K28R037.datum175.root Elkies28.K28R037.datum176.root
    7591 7592 7593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum174 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum174 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum175 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum175 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum176 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum176 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134911) =
      [(7591, 2), (7592, 2), (7593, 2)])

/-- Fully split scalar CSR row 134912, above 77269. -/
theorem row_134912 : ordinaryPi (FullData.A.row (134912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77269) := ⟨Elkies28.K28R037.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134912 : Fin 149155) 77269
    Elkies28.K28R037.datum179.translatedRoot Elkies28.K28R037.datum180.translatedRoot Elkies28.K28R037.datum181.translatedRoot
    Elkies28.K28R037.datum179.exponent Elkies28.K28R037.datum180.exponent Elkies28.K28R037.datum181.exponent
    Elkies28.K28R037.datum179.root Elkies28.K28R037.datum180.root Elkies28.K28R037.datum181.root
    7596 7597 7598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum179 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum179 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum180 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum180 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum181 ∈ Elkies28.K28C037.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum181 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134912) =
      [(7596, 2), (7597, 2), (7598, 2)])

/-- Fully split scalar CSR row 134913, above 77383. -/
theorem row_134913 : ordinaryPi (FullData.A.row (134913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77383) := ⟨Elkies28.K28R037.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134913 : Fin 149155) 77383
    Elkies28.K28R037.datum189.translatedRoot Elkies28.K28R037.datum190.translatedRoot Elkies28.K28R037.datum191.translatedRoot
    Elkies28.K28R037.datum189.exponent Elkies28.K28R037.datum190.exponent Elkies28.K28R037.datum191.exponent
    Elkies28.K28R037.datum189.root Elkies28.K28R037.datum190.root Elkies28.K28R037.datum191.root
    7606 7607 7608
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum189 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum189 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum190 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum190 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum191 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum191 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7608, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134913) =
      [(7606, 2), (7607, 2), (7608, 2)])

/-- Fully split scalar CSR row 134914, above 77479. -/
theorem row_134914 : ordinaryPi (FullData.A.row (134914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77479) := ⟨Elkies28.K28R037.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134914 : Fin 149155) 77479
    Elkies28.K28R037.datum198.translatedRoot Elkies28.K28R037.datum199.translatedRoot Elkies28.K28R038.datum000.translatedRoot
    Elkies28.K28R037.datum198.exponent Elkies28.K28R037.datum199.exponent Elkies28.K28R038.datum000.exponent
    Elkies28.K28R037.datum198.root Elkies28.K28R037.datum199.root Elkies28.K28R038.datum000.root
    7615 7616 7617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum198 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum198 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum199 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum199 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum000 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum000 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134914) =
      [(7615, 2), (7616, 2), (7617, 2)])

/-- Fully split scalar CSR row 134915, above 77513. -/
theorem row_134915 : ordinaryPi (FullData.A.row (134915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77513) := ⟨Elkies28.K28R038.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134915 : Fin 149155) 77513
    Elkies28.K28R038.datum002.translatedRoot Elkies28.K28R038.datum003.translatedRoot Elkies28.K28R038.datum004.translatedRoot
    Elkies28.K28R038.datum002.exponent Elkies28.K28R038.datum003.exponent Elkies28.K28R038.datum004.exponent
    Elkies28.K28R038.datum002.root Elkies28.K28R038.datum003.root Elkies28.K28R038.datum004.root
    7619 7620 7621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum002 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum002 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum003 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum003 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum004 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum004 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134915) =
      [(7619, 2), (7620, 2), (7621, 2)])

/-- Fully split scalar CSR row 134916, above 77543. -/
theorem row_134916 : ordinaryPi (FullData.A.row (134916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77543) := ⟨Elkies28.K28R038.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134916 : Fin 149155) 77543
    Elkies28.K28R038.datum006.translatedRoot Elkies28.K28R038.datum007.translatedRoot Elkies28.K28R038.datum008.translatedRoot
    Elkies28.K28R038.datum006.exponent Elkies28.K28R038.datum007.exponent Elkies28.K28R038.datum008.exponent
    Elkies28.K28R038.datum006.root Elkies28.K28R038.datum007.root Elkies28.K28R038.datum008.root
    7623 7624 7625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum006 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum006 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum007 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum007 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum008 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum008 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134916) =
      [(7623, 2), (7624, 2), (7625, 2)])

/-- Fully split scalar CSR row 134917, above 77551. -/
theorem row_134917 : ordinaryPi (FullData.A.row (134917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77551) := ⟨Elkies28.K28R038.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134917 : Fin 149155) 77551
    Elkies28.K28R038.datum010.translatedRoot Elkies28.K28R038.datum011.translatedRoot Elkies28.K28R038.datum012.translatedRoot
    Elkies28.K28R038.datum010.exponent Elkies28.K28R038.datum011.exponent Elkies28.K28R038.datum012.exponent
    Elkies28.K28R038.datum010.root Elkies28.K28R038.datum011.root Elkies28.K28R038.datum012.root
    7627 7628 7629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum010 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum010 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum011 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum011 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum012 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum012 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134917) =
      [(7627, 2), (7628, 2), (7629, 2)])

/-- Fully split scalar CSR row 134918, above 77557. -/
theorem row_134918 : ordinaryPi (FullData.A.row (134918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77557) := ⟨Elkies28.K28R038.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134918 : Fin 149155) 77557
    Elkies28.K28R038.datum013.translatedRoot Elkies28.K28R038.datum014.translatedRoot Elkies28.K28R038.datum015.translatedRoot
    Elkies28.K28R038.datum013.exponent Elkies28.K28R038.datum014.exponent Elkies28.K28R038.datum015.exponent
    Elkies28.K28R038.datum013.root Elkies28.K28R038.datum014.root Elkies28.K28R038.datum015.root
    7630 7631 7632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum013 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum013 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum014 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum014 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum015 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum015 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134918) =
      [(7630, 2), (7631, 2), (7632, 2)])

/-- Fully split scalar CSR row 134919, above 77587. -/
theorem row_134919 : ordinaryPi (FullData.A.row (134919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77587) := ⟨Elkies28.K28R038.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134919 : Fin 149155) 77587
    Elkies28.K28R038.datum018.translatedRoot Elkies28.K28R038.datum019.translatedRoot Elkies28.K28R038.datum020.translatedRoot
    Elkies28.K28R038.datum018.exponent Elkies28.K28R038.datum019.exponent Elkies28.K28R038.datum020.exponent
    Elkies28.K28R038.datum018.root Elkies28.K28R038.datum019.root Elkies28.K28R038.datum020.root
    7635 7636 7637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum018 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum018 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum019 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum019 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum020 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum020 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134919) =
      [(7635, 2), (7636, 2), (7637, 2)])

/-- Fully split scalar CSR row 134920, above 77611. -/
theorem row_134920 : ordinaryPi (FullData.A.row (134920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77611) := ⟨Elkies28.K28R038.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134920 : Fin 149155) 77611
    Elkies28.K28R038.datum021.translatedRoot Elkies28.K28R038.datum022.translatedRoot Elkies28.K28R038.datum023.translatedRoot
    Elkies28.K28R038.datum021.exponent Elkies28.K28R038.datum022.exponent Elkies28.K28R038.datum023.exponent
    Elkies28.K28R038.datum021.root Elkies28.K28R038.datum022.root Elkies28.K28R038.datum023.root
    7638 7639 7640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum021 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum021 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum022 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum022 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum023 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum023 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134920) =
      [(7638, 2), (7639, 2), (7640, 2)])

/-- Fully split scalar CSR row 134921, above 77621. -/
theorem row_134921 : ordinaryPi (FullData.A.row (134921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77621) := ⟨Elkies28.K28R038.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134921 : Fin 149155) 77621
    Elkies28.K28R038.datum024.translatedRoot Elkies28.K28R038.datum025.translatedRoot Elkies28.K28R038.datum026.translatedRoot
    Elkies28.K28R038.datum024.exponent Elkies28.K28R038.datum025.exponent Elkies28.K28R038.datum026.exponent
    Elkies28.K28R038.datum024.root Elkies28.K28R038.datum025.root Elkies28.K28R038.datum026.root
    7641 7642 7643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum024 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum024 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum025 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum025 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum026 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum026 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134921) =
      [(7641, 2), (7642, 2), (7643, 2)])

/-- Fully split scalar CSR row 134922, above 77687. -/
theorem row_134922 : ordinaryPi (FullData.A.row (134922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77687) := ⟨Elkies28.K28R038.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134922 : Fin 149155) 77687
    Elkies28.K28R038.datum031.translatedRoot Elkies28.K28R038.datum032.translatedRoot Elkies28.K28R038.datum033.translatedRoot
    Elkies28.K28R038.datum031.exponent Elkies28.K28R038.datum032.exponent Elkies28.K28R038.datum033.exponent
    Elkies28.K28R038.datum031.root Elkies28.K28R038.datum032.root Elkies28.K28R038.datum033.root
    7648 7649 7650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum031 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum031 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum032 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum032 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum033 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum033 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134922) =
      [(7648, 2), (7649, 2), (7650, 2)])

/-- Fully split scalar CSR row 134923, above 77699. -/
theorem row_134923 : ordinaryPi (FullData.A.row (134923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77699) := ⟨Elkies28.K28R038.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134923 : Fin 149155) 77699
    Elkies28.K28R038.datum034.translatedRoot Elkies28.K28R038.datum035.translatedRoot Elkies28.K28R038.datum036.translatedRoot
    Elkies28.K28R038.datum034.exponent Elkies28.K28R038.datum035.exponent Elkies28.K28R038.datum036.exponent
    Elkies28.K28R038.datum034.root Elkies28.K28R038.datum035.root Elkies28.K28R038.datum036.root
    7651 7652 7653
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum034 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum034 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum035 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum035 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum036 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum036 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7653, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134923) =
      [(7651, 2), (7652, 2), (7653, 2)])

/-- Fully split scalar CSR row 134924, above 77723. -/
theorem row_134924 : ordinaryPi (FullData.A.row (134924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77723) := ⟨Elkies28.K28R038.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134924 : Fin 149155) 77723
    Elkies28.K28R038.datum039.translatedRoot Elkies28.K28R038.datum040.translatedRoot Elkies28.K28R038.datum041.translatedRoot
    Elkies28.K28R038.datum039.exponent Elkies28.K28R038.datum040.exponent Elkies28.K28R038.datum041.exponent
    Elkies28.K28R038.datum039.root Elkies28.K28R038.datum040.root Elkies28.K28R038.datum041.root
    7656 7657 7658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum039 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum039 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum040 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum040 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum041 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum041 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134924) =
      [(7656, 2), (7657, 2), (7658, 2)])

/-- Fully split scalar CSR row 134925, above 77783. -/
theorem row_134925 : ordinaryPi (FullData.A.row (134925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77783) := ⟨Elkies28.K28R038.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134925 : Fin 149155) 77783
    Elkies28.K28R038.datum046.translatedRoot Elkies28.K28R038.datum047.translatedRoot Elkies28.K28R038.datum048.translatedRoot
    Elkies28.K28R038.datum046.exponent Elkies28.K28R038.datum047.exponent Elkies28.K28R038.datum048.exponent
    Elkies28.K28R038.datum046.root Elkies28.K28R038.datum047.root Elkies28.K28R038.datum048.root
    7663 7664 7665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum046 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum046 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum047 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum047 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum048 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum048 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134925) =
      [(7663, 2), (7664, 2), (7665, 2)])

/-- Fully split scalar CSR row 134926, above 77801. -/
theorem row_134926 : ordinaryPi (FullData.A.row (134926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77801) := ⟨Elkies28.K28R038.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134926 : Fin 149155) 77801
    Elkies28.K28R038.datum050.translatedRoot Elkies28.K28R038.datum051.translatedRoot Elkies28.K28R038.datum052.translatedRoot
    Elkies28.K28R038.datum050.exponent Elkies28.K28R038.datum051.exponent Elkies28.K28R038.datum052.exponent
    Elkies28.K28R038.datum050.root Elkies28.K28R038.datum051.root Elkies28.K28R038.datum052.root
    7667 7668 7669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum050 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum050 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum051 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum051 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum052 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum052 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134926) =
      [(7667, 2), (7668, 2), (7669, 2)])

/-- Fully split scalar CSR row 134927, above 77863. -/
theorem row_134927 : ordinaryPi (FullData.A.row (134927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77863) := ⟨Elkies28.K28R038.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134927 : Fin 149155) 77863
    Elkies28.K28R038.datum054.translatedRoot Elkies28.K28R038.datum055.translatedRoot Elkies28.K28R038.datum056.translatedRoot
    Elkies28.K28R038.datum054.exponent Elkies28.K28R038.datum055.exponent Elkies28.K28R038.datum056.exponent
    Elkies28.K28R038.datum054.root Elkies28.K28R038.datum055.root Elkies28.K28R038.datum056.root
    7671 7672 7673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum054 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum054 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum055 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum055 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum056 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum056 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134927) =
      [(7671, 2), (7672, 2), (7673, 2)])

/-- Fully split scalar CSR row 134928, above 77969. -/
theorem row_134928 : ordinaryPi (FullData.A.row (134928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77969) := ⟨Elkies28.K28R038.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134928 : Fin 149155) 77969
    Elkies28.K28R038.datum061.translatedRoot Elkies28.K28R038.datum062.translatedRoot Elkies28.K28R038.datum063.translatedRoot
    Elkies28.K28R038.datum061.exponent Elkies28.K28R038.datum062.exponent Elkies28.K28R038.datum063.exponent
    Elkies28.K28R038.datum061.root Elkies28.K28R038.datum062.root Elkies28.K28R038.datum063.root
    7678 7679 7680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum061 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum061 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum062 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum062 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum063 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum063 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134928) =
      [(7678, 2), (7679, 2), (7680, 2)])

/-- Fully split scalar CSR row 134929, above 77999. -/
theorem row_134929 : ordinaryPi (FullData.A.row (134929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 77999) := ⟨Elkies28.K28R038.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134929 : Fin 149155) 77999
    Elkies28.K28R038.datum064.translatedRoot Elkies28.K28R038.datum065.translatedRoot Elkies28.K28R038.datum066.translatedRoot
    Elkies28.K28R038.datum064.exponent Elkies28.K28R038.datum065.exponent Elkies28.K28R038.datum066.exponent
    Elkies28.K28R038.datum064.root Elkies28.K28R038.datum065.root Elkies28.K28R038.datum066.root
    7681 7682 7683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum064 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum064 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum065 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum065 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum066 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum066 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134929) =
      [(7681, 2), (7682, 2), (7683, 2)])

/-- Fully split scalar CSR row 134930, above 78049. -/
theorem row_134930 : ordinaryPi (FullData.A.row (134930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78049) := ⟨Elkies28.K28R038.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134930 : Fin 149155) 78049
    Elkies28.K28R038.datum070.translatedRoot Elkies28.K28R038.datum071.translatedRoot Elkies28.K28R038.datum072.translatedRoot
    Elkies28.K28R038.datum070.exponent Elkies28.K28R038.datum071.exponent Elkies28.K28R038.datum072.exponent
    Elkies28.K28R038.datum070.root Elkies28.K28R038.datum071.root Elkies28.K28R038.datum072.root
    7687 7688 7689
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum070 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum070 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum071 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum071 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum072 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum072 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7689, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134930) =
      [(7687, 2), (7688, 2), (7689, 2)])

/-- Fully split scalar CSR row 134931, above 78059. -/
theorem row_134931 : ordinaryPi (FullData.A.row (134931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78059) := ⟨Elkies28.K28R038.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134931 : Fin 149155) 78059
    Elkies28.K28R038.datum073.translatedRoot Elkies28.K28R038.datum074.translatedRoot Elkies28.K28R038.datum075.translatedRoot
    Elkies28.K28R038.datum073.exponent Elkies28.K28R038.datum074.exponent Elkies28.K28R038.datum075.exponent
    Elkies28.K28R038.datum073.root Elkies28.K28R038.datum074.root Elkies28.K28R038.datum075.root
    7690 7691 7692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum073 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum073 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum074 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum074 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum075 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum075 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134931) =
      [(7690, 2), (7691, 2), (7692, 2)])

/-- Fully split scalar CSR row 134932, above 78157. -/
theorem row_134932 : ordinaryPi (FullData.A.row (134932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78157) := ⟨Elkies28.K28R038.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134932 : Fin 149155) 78157
    Elkies28.K28R038.datum080.translatedRoot Elkies28.K28R038.datum081.translatedRoot Elkies28.K28R038.datum082.translatedRoot
    Elkies28.K28R038.datum080.exponent Elkies28.K28R038.datum081.exponent Elkies28.K28R038.datum082.exponent
    Elkies28.K28R038.datum080.root Elkies28.K28R038.datum081.root Elkies28.K28R038.datum082.root
    7697 7698 7699
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum080 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum080 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum081 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum081 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum082 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum082 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7699, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134932) =
      [(7697, 2), (7698, 2), (7699, 2)])

/-- Fully split scalar CSR row 134933, above 78173. -/
theorem row_134933 : ordinaryPi (FullData.A.row (134933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78173) := ⟨Elkies28.K28R038.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134933 : Fin 149155) 78173
    Elkies28.K28R038.datum085.translatedRoot Elkies28.K28R038.datum086.translatedRoot Elkies28.K28R038.datum087.translatedRoot
    Elkies28.K28R038.datum085.exponent Elkies28.K28R038.datum086.exponent Elkies28.K28R038.datum087.exponent
    Elkies28.K28R038.datum085.root Elkies28.K28R038.datum086.root Elkies28.K28R038.datum087.root
    7702 7703 7704
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum085 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum085 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum086 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum086 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum087 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum087 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7704, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134933) =
      [(7702, 2), (7703, 2), (7704, 2)])

/-- Fully split scalar CSR row 134934, above 78277. -/
theorem row_134934 : ordinaryPi (FullData.A.row (134934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78277) := ⟨Elkies28.K28R038.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134934 : Fin 149155) 78277
    Elkies28.K28R038.datum092.translatedRoot Elkies28.K28R038.datum093.translatedRoot Elkies28.K28R038.datum094.translatedRoot
    Elkies28.K28R038.datum092.exponent Elkies28.K28R038.datum093.exponent Elkies28.K28R038.datum094.exponent
    Elkies28.K28R038.datum092.root Elkies28.K28R038.datum093.root Elkies28.K28R038.datum094.root
    7709 7710 7711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum092 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum092 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum093 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum093 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum094 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum094 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134934) =
      [(7709, 2), (7710, 2), (7711, 2)])

/-- Fully split scalar CSR row 134935, above 78283. -/
theorem row_134935 : ordinaryPi (FullData.A.row (134935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78283) := ⟨Elkies28.K28R038.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134935 : Fin 149155) 78283
    Elkies28.K28R038.datum095.translatedRoot Elkies28.K28R038.datum096.translatedRoot Elkies28.K28R038.datum097.translatedRoot
    Elkies28.K28R038.datum095.exponent Elkies28.K28R038.datum096.exponent Elkies28.K28R038.datum097.exponent
    Elkies28.K28R038.datum095.root Elkies28.K28R038.datum096.root Elkies28.K28R038.datum097.root
    7712 7713 7714
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum095 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum095 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum096 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum096 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum097 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum097 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7714, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134935) =
      [(7712, 2), (7713, 2), (7714, 2)])

/-- Fully split scalar CSR row 134936, above 78317. -/
theorem row_134936 : ordinaryPi (FullData.A.row (134936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78317) := ⟨Elkies28.K28R038.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134936 : Fin 149155) 78317
    Elkies28.K28R038.datum100.translatedRoot Elkies28.K28R038.datum101.translatedRoot Elkies28.K28R038.datum102.translatedRoot
    Elkies28.K28R038.datum100.exponent Elkies28.K28R038.datum101.exponent Elkies28.K28R038.datum102.exponent
    Elkies28.K28R038.datum100.root Elkies28.K28R038.datum101.root Elkies28.K28R038.datum102.root
    7717 7718 7719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum100 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum100 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum101 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum101 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum102 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum102 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134936) =
      [(7717, 2), (7718, 2), (7719, 2)])

/-- Fully split scalar CSR row 134937, above 78367. -/
theorem row_134937 : ordinaryPi (FullData.A.row (134937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78367) := ⟨Elkies28.K28R038.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134937 : Fin 149155) 78367
    Elkies28.K28R038.datum103.translatedRoot Elkies28.K28R038.datum104.translatedRoot Elkies28.K28R038.datum105.translatedRoot
    Elkies28.K28R038.datum103.exponent Elkies28.K28R038.datum104.exponent Elkies28.K28R038.datum105.exponent
    Elkies28.K28R038.datum103.root Elkies28.K28R038.datum104.root Elkies28.K28R038.datum105.root
    7720 7721 7722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum103 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum103 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum104 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum104 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum105 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum105 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134937) =
      [(7720, 2), (7721, 2), (7722, 2)])

/-- Fully split scalar CSR row 134938, above 78479. -/
theorem row_134938 : ordinaryPi (FullData.A.row (134938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78479) := ⟨Elkies28.K28R038.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134938 : Fin 149155) 78479
    Elkies28.K28R038.datum108.translatedRoot Elkies28.K28R038.datum109.translatedRoot Elkies28.K28R038.datum110.translatedRoot
    Elkies28.K28R038.datum108.exponent Elkies28.K28R038.datum109.exponent Elkies28.K28R038.datum110.exponent
    Elkies28.K28R038.datum108.root Elkies28.K28R038.datum109.root Elkies28.K28R038.datum110.root
    7725 7726 7727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum108 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum108 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum109 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum109 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum110 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum110 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134938) =
      [(7725, 2), (7726, 2), (7727, 2)])

/-- Fully split scalar CSR row 134939, above 78511. -/
theorem row_134939 : ordinaryPi (FullData.A.row (134939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78511) := ⟨Elkies28.K28R038.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134939 : Fin 149155) 78511
    Elkies28.K28R038.datum113.translatedRoot Elkies28.K28R038.datum114.translatedRoot Elkies28.K28R038.datum115.translatedRoot
    Elkies28.K28R038.datum113.exponent Elkies28.K28R038.datum114.exponent Elkies28.K28R038.datum115.exponent
    Elkies28.K28R038.datum113.root Elkies28.K28R038.datum114.root Elkies28.K28R038.datum115.root
    7730 7731 7732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum113 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum113 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum114 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum114 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum115 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum115 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134939) =
      [(7730, 2), (7731, 2), (7732, 2)])

/-- Fully split scalar CSR row 134940, above 78569. -/
theorem row_134940 : ordinaryPi (FullData.A.row (134940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78569) := ⟨Elkies28.K28R038.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134940 : Fin 149155) 78569
    Elkies28.K28R038.datum119.translatedRoot Elkies28.K28R038.datum120.translatedRoot Elkies28.K28R038.datum121.translatedRoot
    Elkies28.K28R038.datum119.exponent Elkies28.K28R038.datum120.exponent Elkies28.K28R038.datum121.exponent
    Elkies28.K28R038.datum119.root Elkies28.K28R038.datum120.root Elkies28.K28R038.datum121.root
    7736 7737 7738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum119 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum119 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum120 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum120 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum121 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum121 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134940) =
      [(7736, 2), (7737, 2), (7738, 2)])

/-- Fully split scalar CSR row 134941, above 78607. -/
theorem row_134941 : ordinaryPi (FullData.A.row (134941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78607) := ⟨Elkies28.K28R038.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134941 : Fin 149155) 78607
    Elkies28.K28R038.datum125.translatedRoot Elkies28.K28R038.datum126.translatedRoot Elkies28.K28R038.datum127.translatedRoot
    Elkies28.K28R038.datum125.exponent Elkies28.K28R038.datum126.exponent Elkies28.K28R038.datum127.exponent
    Elkies28.K28R038.datum125.root Elkies28.K28R038.datum126.root Elkies28.K28R038.datum127.root
    7742 7743 7744
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum125 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum125 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum126 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum126 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum127 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum127 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7744, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134941) =
      [(7742, 2), (7743, 2), (7744, 2)])

/-- Fully split scalar CSR row 134942, above 78649. -/
theorem row_134942 : ordinaryPi (FullData.A.row (134942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78649) := ⟨Elkies28.K28R038.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134942 : Fin 149155) 78649
    Elkies28.K28R038.datum129.translatedRoot Elkies28.K28R038.datum130.translatedRoot Elkies28.K28R038.datum131.translatedRoot
    Elkies28.K28R038.datum129.exponent Elkies28.K28R038.datum130.exponent Elkies28.K28R038.datum131.exponent
    Elkies28.K28R038.datum129.root Elkies28.K28R038.datum130.root Elkies28.K28R038.datum131.root
    7746 7747 7748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum129 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum129 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum130 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum130 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum131 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum131 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134942) =
      [(7746, 2), (7747, 2), (7748, 2)])

/-- Fully split scalar CSR row 134943, above 78653. -/
theorem row_134943 : ordinaryPi (FullData.A.row (134943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78653) := ⟨Elkies28.K28R038.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134943 : Fin 149155) 78653
    Elkies28.K28R038.datum132.translatedRoot Elkies28.K28R038.datum133.translatedRoot Elkies28.K28R038.datum134.translatedRoot
    Elkies28.K28R038.datum132.exponent Elkies28.K28R038.datum133.exponent Elkies28.K28R038.datum134.exponent
    Elkies28.K28R038.datum132.root Elkies28.K28R038.datum133.root Elkies28.K28R038.datum134.root
    7749 7750 7751
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum132 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum132 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum133 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum133 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum134 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum134 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7751, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134943) =
      [(7749, 2), (7750, 2), (7751, 2)])

/-- Fully split scalar CSR row 134944, above 78823. -/
theorem row_134944 : ordinaryPi (FullData.A.row (134944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78823) := ⟨Elkies28.K28R038.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134944 : Fin 149155) 78823
    Elkies28.K28R038.datum141.translatedRoot Elkies28.K28R038.datum142.translatedRoot Elkies28.K28R038.datum143.translatedRoot
    Elkies28.K28R038.datum141.exponent Elkies28.K28R038.datum142.exponent Elkies28.K28R038.datum143.exponent
    Elkies28.K28R038.datum141.root Elkies28.K28R038.datum142.root Elkies28.K28R038.datum143.root
    7758 7759 7760
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum141 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum141 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum142 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum142 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum143 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum143 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7760, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134944) =
      [(7758, 2), (7759, 2), (7760, 2)])

/-- Fully split scalar CSR row 134945, above 78853. -/
theorem row_134945 : ordinaryPi (FullData.A.row (134945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78853) := ⟨Elkies28.K28R038.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134945 : Fin 149155) 78853
    Elkies28.K28R038.datum145.translatedRoot Elkies28.K28R038.datum146.translatedRoot Elkies28.K28R038.datum147.translatedRoot
    Elkies28.K28R038.datum145.exponent Elkies28.K28R038.datum146.exponent Elkies28.K28R038.datum147.exponent
    Elkies28.K28R038.datum145.root Elkies28.K28R038.datum146.root Elkies28.K28R038.datum147.root
    7762 7763 7764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum145 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum145 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum146 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum146 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum147 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum147 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134945) =
      [(7762, 2), (7763, 2), (7764, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
