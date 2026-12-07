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
/-- Fully split scalar CSR row 143346, above 725603. -/
theorem row_143346 : ordinaryPi (FullData.A.row (143346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725603) := ⟨Elkies28.K28Z010.datum837.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143346 : Fin 149155) 725603
    Elkies28.K28Z010.datum837.translatedRoot Elkies28.K28Z010.datum838.translatedRoot Elkies28.K28Z010.datum839.translatedRoot
    Elkies28.K28Z010.datum837.exponent Elkies28.K28Z010.datum838.exponent Elkies28.K28Z010.datum839.exponent
    Elkies28.K28Z010.datum837.root Elkies28.K28Z010.datum838.root Elkies28.K28Z010.datum839.root
    58254 58255 58256
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum837 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum837 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum837 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum838 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum838 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum838 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum839 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum839 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum839 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58256, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143346) =
      [(58254, 2), (58255, 2), (58256, 2)])

/-- Fully split scalar CSR row 143347, above 725639. -/
theorem row_143347 : ordinaryPi (FullData.A.row (143347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725639) := ⟨Elkies28.K28Z010.datum840.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143347 : Fin 149155) 725639
    Elkies28.K28Z010.datum840.translatedRoot Elkies28.K28Z010.datum841.translatedRoot Elkies28.K28Z010.datum842.translatedRoot
    Elkies28.K28Z010.datum840.exponent Elkies28.K28Z010.datum841.exponent Elkies28.K28Z010.datum842.exponent
    Elkies28.K28Z010.datum840.root Elkies28.K28Z010.datum841.root Elkies28.K28Z010.datum842.root
    58257 58258 58259
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum840 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum840 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum840 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum841 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum841 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum841 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum842 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum842 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum842 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58259, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143347) =
      [(58257, 2), (58258, 2), (58259, 2)])

/-- Fully split scalar CSR row 143348, above 725653. -/
theorem row_143348 : ordinaryPi (FullData.A.row (143348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725653) := ⟨Elkies28.K28Z010.datum843.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143348 : Fin 149155) 725653
    Elkies28.K28Z010.datum843.translatedRoot Elkies28.K28Z010.datum844.translatedRoot Elkies28.K28Z010.datum845.translatedRoot
    Elkies28.K28Z010.datum843.exponent Elkies28.K28Z010.datum844.exponent Elkies28.K28Z010.datum845.exponent
    Elkies28.K28Z010.datum843.root Elkies28.K28Z010.datum844.root Elkies28.K28Z010.datum845.root
    58260 58261 58262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum843 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum843 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum843 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum844 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum844 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum844 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum845 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum845 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum845 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143348) =
      [(58260, 2), (58261, 2), (58262, 2)])

/-- Fully split scalar CSR row 143349, above 725723. -/
theorem row_143349 : ordinaryPi (FullData.A.row (143349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725723) := ⟨Elkies28.K28Z010.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143349 : Fin 149155) 725723
    Elkies28.K28Z010.datum847.translatedRoot Elkies28.K28Z010.datum848.translatedRoot Elkies28.K28Z010.datum849.translatedRoot
    Elkies28.K28Z010.datum847.exponent Elkies28.K28Z010.datum848.exponent Elkies28.K28Z010.datum849.exponent
    Elkies28.K28Z010.datum847.root Elkies28.K28Z010.datum848.root Elkies28.K28Z010.datum849.root
    58264 58265 58266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum847 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum847 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum847 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum848 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum848 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum848 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum849 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum849 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum849 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143349) =
      [(58264, 2), (58265, 2), (58266, 2)])

/-- Fully split scalar CSR row 143350, above 725891. -/
theorem row_143350 : ordinaryPi (FullData.A.row (143350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725891) := ⟨Elkies28.K28Z010.datum860.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143350 : Fin 149155) 725891
    Elkies28.K28Z010.datum860.translatedRoot Elkies28.K28Z010.datum861.translatedRoot Elkies28.K28Z010.datum862.translatedRoot
    Elkies28.K28Z010.datum860.exponent Elkies28.K28Z010.datum861.exponent Elkies28.K28Z010.datum862.exponent
    Elkies28.K28Z010.datum860.root Elkies28.K28Z010.datum861.root Elkies28.K28Z010.datum862.root
    58277 58278 58279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum860 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum860 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum860 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum861 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum861 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum861 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum862 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum862 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum862 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143350) =
      [(58277, 2), (58278, 2), (58279, 2)])

/-- Fully split scalar CSR row 143351, above 726007. -/
theorem row_143351 : ordinaryPi (FullData.A.row (143351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726007) := ⟨Elkies28.K28Z010.datum869.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143351 : Fin 149155) 726007
    Elkies28.K28Z010.datum869.translatedRoot Elkies28.K28Z010.datum870.translatedRoot Elkies28.K28Z010.datum871.translatedRoot
    Elkies28.K28Z010.datum869.exponent Elkies28.K28Z010.datum870.exponent Elkies28.K28Z010.datum871.exponent
    Elkies28.K28Z010.datum869.root Elkies28.K28Z010.datum870.root Elkies28.K28Z010.datum871.root
    58286 58287 58288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum869 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum869 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum869 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum870 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum870 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum870 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum871 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum871 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum871 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143351) =
      [(58286, 2), (58287, 2), (58288, 2)])

/-- Fully split scalar CSR row 143352, above 726091. -/
theorem row_143352 : ordinaryPi (FullData.A.row (143352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726091) := ⟨Elkies28.K28Z010.datum874.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143352 : Fin 149155) 726091
    Elkies28.K28Z010.datum874.translatedRoot Elkies28.K28Z010.datum875.translatedRoot Elkies28.K28Z010.datum876.translatedRoot
    Elkies28.K28Z010.datum874.exponent Elkies28.K28Z010.datum875.exponent Elkies28.K28Z010.datum876.exponent
    Elkies28.K28Z010.datum874.root Elkies28.K28Z010.datum875.root Elkies28.K28Z010.datum876.root
    58291 58292 58293
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum874 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum874 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum874 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum875 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum875 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum875 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum876 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum876 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum876 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58293, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143352) =
      [(58291, 2), (58292, 2), (58293, 2)])

/-- Fully split scalar CSR row 143353, above 726149. -/
theorem row_143353 : ordinaryPi (FullData.A.row (143353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726149) := ⟨Elkies28.K28Z010.datum878.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143353 : Fin 149155) 726149
    Elkies28.K28Z010.datum878.translatedRoot Elkies28.K28Z010.datum879.translatedRoot Elkies28.K28Z010.datum880.translatedRoot
    Elkies28.K28Z010.datum878.exponent Elkies28.K28Z010.datum879.exponent Elkies28.K28Z010.datum880.exponent
    Elkies28.K28Z010.datum878.root Elkies28.K28Z010.datum879.root Elkies28.K28Z010.datum880.root
    58295 58296 58297
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum878 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum878 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum878 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum879 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum879 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum879 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum880 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum880 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum880 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58297, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143353) =
      [(58295, 2), (58296, 2), (58297, 2)])

/-- Fully split scalar CSR row 143354, above 726289. -/
theorem row_143354 : ordinaryPi (FullData.A.row (143354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726289) := ⟨Elkies28.K28Z010.datum884.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143354 : Fin 149155) 726289
    Elkies28.K28Z010.datum884.translatedRoot Elkies28.K28Z010.datum885.translatedRoot Elkies28.K28Z010.datum886.translatedRoot
    Elkies28.K28Z010.datum884.exponent Elkies28.K28Z010.datum885.exponent Elkies28.K28Z010.datum886.exponent
    Elkies28.K28Z010.datum884.root Elkies28.K28Z010.datum885.root Elkies28.K28Z010.datum886.root
    58301 58302 58303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum884 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum884 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum884 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum885 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum885 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum885 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum886 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum886 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum886 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143354) =
      [(58301, 2), (58302, 2), (58303, 2)])

/-- Fully split scalar CSR row 143355, above 726589. -/
theorem row_143355 : ordinaryPi (FullData.A.row (143355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726589) := ⟨Elkies28.K28Z010.datum899.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143355 : Fin 149155) 726589
    Elkies28.K28Z010.datum899.translatedRoot Elkies28.K28Z010.datum900.translatedRoot Elkies28.K28Z010.datum901.translatedRoot
    Elkies28.K28Z010.datum899.exponent Elkies28.K28Z010.datum900.exponent Elkies28.K28Z010.datum901.exponent
    Elkies28.K28Z010.datum899.root Elkies28.K28Z010.datum900.root Elkies28.K28Z010.datum901.root
    58316 58317 58318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum899 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum899 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum899 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum900 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum900 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum900 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum901 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum901 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum901 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143355) =
      [(58316, 2), (58317, 2), (58318, 2)])

/-- Fully split scalar CSR row 143356, above 726659. -/
theorem row_143356 : ordinaryPi (FullData.A.row (143356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726659) := ⟨Elkies28.K28Z010.datum905.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143356 : Fin 149155) 726659
    Elkies28.K28Z010.datum905.translatedRoot Elkies28.K28Z010.datum906.translatedRoot Elkies28.K28Z010.datum907.translatedRoot
    Elkies28.K28Z010.datum905.exponent Elkies28.K28Z010.datum906.exponent Elkies28.K28Z010.datum907.exponent
    Elkies28.K28Z010.datum905.root Elkies28.K28Z010.datum906.root Elkies28.K28Z010.datum907.root
    58322 58323 58324
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum905 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum905 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum905 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum906 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum906 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum906 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum907 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum907 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum907 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58324, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143356) =
      [(58322, 2), (58323, 2), (58324, 2)])

/-- Fully split scalar CSR row 143357, above 726679. -/
theorem row_143357 : ordinaryPi (FullData.A.row (143357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726679) := ⟨Elkies28.K28Z010.datum908.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143357 : Fin 149155) 726679
    Elkies28.K28Z010.datum908.translatedRoot Elkies28.K28Z010.datum909.translatedRoot Elkies28.K28Z010.datum910.translatedRoot
    Elkies28.K28Z010.datum908.exponent Elkies28.K28Z010.datum909.exponent Elkies28.K28Z010.datum910.exponent
    Elkies28.K28Z010.datum908.root Elkies28.K28Z010.datum909.root Elkies28.K28Z010.datum910.root
    58325 58326 58327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum908 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum908 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum908 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum909 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum909 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum909 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum910 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum910 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum910 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143357) =
      [(58325, 2), (58326, 2), (58327, 2)])

/-- Fully split scalar CSR row 143358, above 726787. -/
theorem row_143358 : ordinaryPi (FullData.A.row (143358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726787) := ⟨Elkies28.K28Z010.datum915.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143358 : Fin 149155) 726787
    Elkies28.K28Z010.datum915.translatedRoot Elkies28.K28Z010.datum916.translatedRoot Elkies28.K28Z010.datum917.translatedRoot
    Elkies28.K28Z010.datum915.exponent Elkies28.K28Z010.datum916.exponent Elkies28.K28Z010.datum917.exponent
    Elkies28.K28Z010.datum915.root Elkies28.K28Z010.datum916.root Elkies28.K28Z010.datum917.root
    58332 58333 58334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum915 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum915 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum915 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum916 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum916 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum916 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum917 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum917 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum917 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143358) =
      [(58332, 2), (58333, 2), (58334, 2)])

/-- Fully split scalar CSR row 143359, above 726809. -/
theorem row_143359 : ordinaryPi (FullData.A.row (143359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726809) := ⟨Elkies28.K28Z010.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143359 : Fin 149155) 726809
    Elkies28.K28Z010.datum918.translatedRoot Elkies28.K28Z010.datum919.translatedRoot Elkies28.K28Z010.datum920.translatedRoot
    Elkies28.K28Z010.datum918.exponent Elkies28.K28Z010.datum919.exponent Elkies28.K28Z010.datum920.exponent
    Elkies28.K28Z010.datum918.root Elkies28.K28Z010.datum919.root Elkies28.K28Z010.datum920.root
    58335 58336 58337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum918 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum918 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum918 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum919 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum919 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum919 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum920 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum920 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum920 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143359) =
      [(58335, 2), (58336, 2), (58337, 2)])

/-- Fully split scalar CSR row 143360, above 726811. -/
theorem row_143360 : ordinaryPi (FullData.A.row (143360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726811) := ⟨Elkies28.K28Z010.datum921.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143360 : Fin 149155) 726811
    Elkies28.K28Z010.datum921.translatedRoot Elkies28.K28Z010.datum922.translatedRoot Elkies28.K28Z010.datum923.translatedRoot
    Elkies28.K28Z010.datum921.exponent Elkies28.K28Z010.datum922.exponent Elkies28.K28Z010.datum923.exponent
    Elkies28.K28Z010.datum921.root Elkies28.K28Z010.datum922.root Elkies28.K28Z010.datum923.root
    58338 58339 58340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum921 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum921 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum921 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum922 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum922 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum922 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum923 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum923 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum923 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143360) =
      [(58338, 2), (58339, 2), (58340, 2)])

/-- Fully split scalar CSR row 143361, above 726853. -/
theorem row_143361 : ordinaryPi (FullData.A.row (143361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726853) := ⟨Elkies28.K28Z010.datum925.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143361 : Fin 149155) 726853
    Elkies28.K28Z010.datum925.translatedRoot Elkies28.K28Z010.datum926.translatedRoot Elkies28.K28Z010.datum927.translatedRoot
    Elkies28.K28Z010.datum925.exponent Elkies28.K28Z010.datum926.exponent Elkies28.K28Z010.datum927.exponent
    Elkies28.K28Z010.datum925.root Elkies28.K28Z010.datum926.root Elkies28.K28Z010.datum927.root
    58342 58343 58344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum925 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum925 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum925 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum926 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum926 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum926 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum927 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum927 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum927 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143361) =
      [(58342, 2), (58343, 2), (58344, 2)])

/-- Fully split scalar CSR row 143362, above 726893. -/
theorem row_143362 : ordinaryPi (FullData.A.row (143362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726893) := ⟨Elkies28.K28Z010.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143362 : Fin 149155) 726893
    Elkies28.K28Z010.datum928.translatedRoot Elkies28.K28Z010.datum929.translatedRoot Elkies28.K28Z010.datum930.translatedRoot
    Elkies28.K28Z010.datum928.exponent Elkies28.K28Z010.datum929.exponent Elkies28.K28Z010.datum930.exponent
    Elkies28.K28Z010.datum928.root Elkies28.K28Z010.datum929.root Elkies28.K28Z010.datum930.root
    58345 58346 58347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum928 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum928 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum928 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum929 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum929 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum929 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum930 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum930 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum930 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143362) =
      [(58345, 2), (58346, 2), (58347, 2)])

/-- Fully split scalar CSR row 143363, above 726983. -/
theorem row_143363 : ordinaryPi (FullData.A.row (143363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 726983) := ⟨Elkies28.K28Z010.datum935.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143363 : Fin 149155) 726983
    Elkies28.K28Z010.datum935.translatedRoot Elkies28.K28Z010.datum936.translatedRoot Elkies28.K28Z010.datum937.translatedRoot
    Elkies28.K28Z010.datum935.exponent Elkies28.K28Z010.datum936.exponent Elkies28.K28Z010.datum937.exponent
    Elkies28.K28Z010.datum935.root Elkies28.K28Z010.datum936.root Elkies28.K28Z010.datum937.root
    58352 58353 58354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum935 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum935 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum935 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum936 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum936 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum936 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum937 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum937 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum937 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143363) =
      [(58352, 2), (58353, 2), (58354, 2)])

/-- Fully split scalar CSR row 143364, above 727019. -/
theorem row_143364 : ordinaryPi (FullData.A.row (143364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 727019) := ⟨Elkies28.K28Z010.datum940.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143364 : Fin 149155) 727019
    Elkies28.K28Z010.datum940.translatedRoot Elkies28.K28Z010.datum941.translatedRoot Elkies28.K28Z010.datum942.translatedRoot
    Elkies28.K28Z010.datum940.exponent Elkies28.K28Z010.datum941.exponent Elkies28.K28Z010.datum942.exponent
    Elkies28.K28Z010.datum940.root Elkies28.K28Z010.datum941.root Elkies28.K28Z010.datum942.root
    58357 58358 58359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum940 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum940 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum940 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum941 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum941 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum941 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum942 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum942 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum942 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143364) =
      [(58357, 2), (58358, 2), (58359, 2)])

/-- Fully split scalar CSR row 143365, above 727061. -/
theorem row_143365 : ordinaryPi (FullData.A.row (143365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 727061) := ⟨Elkies28.K28Z010.datum945.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143365 : Fin 149155) 727061
    Elkies28.K28Z010.datum945.translatedRoot Elkies28.K28Z010.datum946.translatedRoot Elkies28.K28Z010.datum947.translatedRoot
    Elkies28.K28Z010.datum945.exponent Elkies28.K28Z010.datum946.exponent Elkies28.K28Z010.datum947.exponent
    Elkies28.K28Z010.datum945.root Elkies28.K28Z010.datum946.root Elkies28.K28Z010.datum947.root
    58362 58363 58364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum945 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum945 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum945 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum946 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum946 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum946 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum947 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum947 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum947 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143365) =
      [(58362, 2), (58363, 2), (58364, 2)])

/-- Fully split scalar CSR row 143366, above 727289. -/
theorem row_143366 : ordinaryPi (FullData.A.row (143366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 727289) := ⟨Elkies28.K28Z010.datum959.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143366 : Fin 149155) 727289
    Elkies28.K28Z010.datum959.translatedRoot Elkies28.K28Z010.datum960.translatedRoot Elkies28.K28Z010.datum961.translatedRoot
    Elkies28.K28Z010.datum959.exponent Elkies28.K28Z010.datum960.exponent Elkies28.K28Z010.datum961.exponent
    Elkies28.K28Z010.datum959.root Elkies28.K28Z010.datum960.root Elkies28.K28Z010.datum961.root
    58376 58377 58378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum959 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum959 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum959 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum960 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum960 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum960 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum961 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum961 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum961 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143366) =
      [(58376, 2), (58377, 2), (58378, 2)])

/-- Fully split scalar CSR row 143367, above 727313. -/
theorem row_143367 : ordinaryPi (FullData.A.row (143367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 727313) := ⟨Elkies28.K28Z010.datum963.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143367 : Fin 149155) 727313
    Elkies28.K28Z010.datum963.translatedRoot Elkies28.K28Z010.datum964.translatedRoot Elkies28.K28Z010.datum965.translatedRoot
    Elkies28.K28Z010.datum963.exponent Elkies28.K28Z010.datum964.exponent Elkies28.K28Z010.datum965.exponent
    Elkies28.K28Z010.datum963.root Elkies28.K28Z010.datum964.root Elkies28.K28Z010.datum965.root
    58380 58381 58382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum963 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum963 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum963 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum964 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum964 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum964 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum965 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum965 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum965 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143367) =
      [(58380, 2), (58381, 2), (58382, 2)])

/-- Fully split scalar CSR row 143368, above 727577. -/
theorem row_143368 : ordinaryPi (FullData.A.row (143368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 727577) := ⟨Elkies28.K28Z010.datum977.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143368 : Fin 149155) 727577
    Elkies28.K28Z010.datum977.translatedRoot Elkies28.K28Z010.datum978.translatedRoot Elkies28.K28Z010.datum979.translatedRoot
    Elkies28.K28Z010.datum977.exponent Elkies28.K28Z010.datum978.exponent Elkies28.K28Z010.datum979.exponent
    Elkies28.K28Z010.datum977.root Elkies28.K28Z010.datum978.root Elkies28.K28Z010.datum979.root
    58394 58395 58396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum977 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum977 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum977 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum978 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum978 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum978 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum979 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum979 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum979 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143368) =
      [(58394, 2), (58395, 2), (58396, 2)])

/-- Fully split scalar CSR row 143369, above 727717. -/
theorem row_143369 : ordinaryPi (FullData.A.row (143369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 727717) := ⟨Elkies28.K28Z010.datum984.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143369 : Fin 149155) 727717
    Elkies28.K28Z010.datum984.translatedRoot Elkies28.K28Z010.datum985.translatedRoot Elkies28.K28Z010.datum986.translatedRoot
    Elkies28.K28Z010.datum984.exponent Elkies28.K28Z010.datum985.exponent Elkies28.K28Z010.datum986.exponent
    Elkies28.K28Z010.datum984.root Elkies28.K28Z010.datum985.root Elkies28.K28Z010.datum986.root
    58401 58402 58403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum984 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum984 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum984 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum985 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum985 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum985 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum986 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum986 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum986 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143369) =
      [(58401, 2), (58402, 2), (58403, 2)])

/-- Fully split scalar CSR row 143370, above 727763. -/
theorem row_143370 : ordinaryPi (FullData.A.row (143370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 727763) := ⟨Elkies28.K28Z010.datum990.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143370 : Fin 149155) 727763
    Elkies28.K28Z010.datum990.translatedRoot Elkies28.K28Z010.datum991.translatedRoot Elkies28.K28Z010.datum992.translatedRoot
    Elkies28.K28Z010.datum990.exponent Elkies28.K28Z010.datum991.exponent Elkies28.K28Z010.datum992.exponent
    Elkies28.K28Z010.datum990.root Elkies28.K28Z010.datum991.root Elkies28.K28Z010.datum992.root
    58407 58408 58409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum990 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum990 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum990 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum991 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum991 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum991 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum992 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum992 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum992 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143370) =
      [(58407, 2), (58408, 2), (58409, 2)])

/-- Fully split scalar CSR row 143371, above 727843. -/
theorem row_143371 : ordinaryPi (FullData.A.row (143371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 727843) := ⟨Elkies28.K28Z010.datum997.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143371 : Fin 149155) 727843
    Elkies28.K28Z010.datum997.translatedRoot Elkies28.K28Z010.datum998.translatedRoot Elkies28.K28Z010.datum999.translatedRoot
    Elkies28.K28Z010.datum997.exponent Elkies28.K28Z010.datum998.exponent Elkies28.K28Z010.datum999.exponent
    Elkies28.K28Z010.datum997.root Elkies28.K28Z010.datum998.root Elkies28.K28Z010.datum999.root
    58414 58415 58416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum997 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum997 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum997 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum998 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum998 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum998 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum999 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum999 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum999 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143371) =
      [(58414, 2), (58415, 2), (58416, 2)])

/-- Fully split scalar CSR row 143372, above 727877. -/
theorem row_143372 : ordinaryPi (FullData.A.row (143372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 727877) := ⟨Elkies28.K28Z011.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143372 : Fin 149155) 727877
    Elkies28.K28Z011.datum001.translatedRoot Elkies28.K28Z011.datum002.translatedRoot Elkies28.K28Z011.datum003.translatedRoot
    Elkies28.K28Z011.datum001.exponent Elkies28.K28Z011.datum002.exponent Elkies28.K28Z011.datum003.exponent
    Elkies28.K28Z011.datum001.root Elkies28.K28Z011.datum002.root Elkies28.K28Z011.datum003.root
    58418 58419 58420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum001 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum001 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum001 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum002 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum002 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum002 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum003 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum003 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum003 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143372) =
      [(58418, 2), (58419, 2), (58420, 2)])

/-- Fully split scalar CSR row 143373, above 727981. -/
theorem row_143373 : ordinaryPi (FullData.A.row (143373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 727981) := ⟨Elkies28.K28Z011.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143373 : Fin 149155) 727981
    Elkies28.K28Z011.datum007.translatedRoot Elkies28.K28Z011.datum008.translatedRoot Elkies28.K28Z011.datum009.translatedRoot
    Elkies28.K28Z011.datum007.exponent Elkies28.K28Z011.datum008.exponent Elkies28.K28Z011.datum009.exponent
    Elkies28.K28Z011.datum007.root Elkies28.K28Z011.datum008.root Elkies28.K28Z011.datum009.root
    58424 58425 58426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum007 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum007 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum007 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum008 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum008 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum008 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum009 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum009 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum009 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143373) =
      [(58424, 2), (58425, 2), (58426, 2)])

/-- Fully split scalar CSR row 143374, above 728191. -/
theorem row_143374 : ordinaryPi (FullData.A.row (143374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728191) := ⟨Elkies28.K28Z011.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143374 : Fin 149155) 728191
    Elkies28.K28Z011.datum017.translatedRoot Elkies28.K28Z011.datum018.translatedRoot Elkies28.K28Z011.datum019.translatedRoot
    Elkies28.K28Z011.datum017.exponent Elkies28.K28Z011.datum018.exponent Elkies28.K28Z011.datum019.exponent
    Elkies28.K28Z011.datum017.root Elkies28.K28Z011.datum018.root Elkies28.K28Z011.datum019.root
    58434 58435 58436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum017 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum017 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum017 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum018 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum018 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum018 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum019 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum019 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum019 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143374) =
      [(58434, 2), (58435, 2), (58436, 2)])

/-- Fully split scalar CSR row 143375, above 728207. -/
theorem row_143375 : ordinaryPi (FullData.A.row (143375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728207) := ⟨Elkies28.K28Z011.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143375 : Fin 149155) 728207
    Elkies28.K28Z011.datum020.translatedRoot Elkies28.K28Z011.datum021.translatedRoot Elkies28.K28Z011.datum022.translatedRoot
    Elkies28.K28Z011.datum020.exponent Elkies28.K28Z011.datum021.exponent Elkies28.K28Z011.datum022.exponent
    Elkies28.K28Z011.datum020.root Elkies28.K28Z011.datum021.root Elkies28.K28Z011.datum022.root
    58437 58438 58439
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum020 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum020 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum020 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum021 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum021 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum021 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum022 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum022 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum022 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58439, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143375) =
      [(58437, 2), (58438, 2), (58439, 2)])

/-- Fully split scalar CSR row 143376, above 728293. -/
theorem row_143376 : ordinaryPi (FullData.A.row (143376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728293) := ⟨Elkies28.K28Z011.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143376 : Fin 149155) 728293
    Elkies28.K28Z011.datum026.translatedRoot Elkies28.K28Z011.datum027.translatedRoot Elkies28.K28Z011.datum028.translatedRoot
    Elkies28.K28Z011.datum026.exponent Elkies28.K28Z011.datum027.exponent Elkies28.K28Z011.datum028.exponent
    Elkies28.K28Z011.datum026.root Elkies28.K28Z011.datum027.root Elkies28.K28Z011.datum028.root
    58443 58444 58445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum026 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum026 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum026 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum027 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum027 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum027 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum028 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum028 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum028 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143376) =
      [(58443, 2), (58444, 2), (58445, 2)])

/-- Fully split scalar CSR row 143377, above 728303. -/
theorem row_143377 : ordinaryPi (FullData.A.row (143377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728303) := ⟨Elkies28.K28Z011.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143377 : Fin 149155) 728303
    Elkies28.K28Z011.datum029.translatedRoot Elkies28.K28Z011.datum030.translatedRoot Elkies28.K28Z011.datum031.translatedRoot
    Elkies28.K28Z011.datum029.exponent Elkies28.K28Z011.datum030.exponent Elkies28.K28Z011.datum031.exponent
    Elkies28.K28Z011.datum029.root Elkies28.K28Z011.datum030.root Elkies28.K28Z011.datum031.root
    58446 58447 58448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum029 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum029 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum029 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum030 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum030 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum030 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum031 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum031 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum031 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143377) =
      [(58446, 2), (58447, 2), (58448, 2)])

/-- Fully split scalar CSR row 143378, above 728627. -/
theorem row_143378 : ordinaryPi (FullData.A.row (143378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728627) := ⟨Elkies28.K28Z011.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143378 : Fin 149155) 728627
    Elkies28.K28Z011.datum044.translatedRoot Elkies28.K28Z011.datum045.translatedRoot Elkies28.K28Z011.datum046.translatedRoot
    Elkies28.K28Z011.datum044.exponent Elkies28.K28Z011.datum045.exponent Elkies28.K28Z011.datum046.exponent
    Elkies28.K28Z011.datum044.root Elkies28.K28Z011.datum045.root Elkies28.K28Z011.datum046.root
    58461 58462 58463
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum044 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum044 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum044 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum045 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum045 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum045 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum046 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum046 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum046 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58463, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143378) =
      [(58461, 2), (58462, 2), (58463, 2)])

/-- Fully split scalar CSR row 143379, above 728681. -/
theorem row_143379 : ordinaryPi (FullData.A.row (143379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728681) := ⟨Elkies28.K28Z011.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143379 : Fin 149155) 728681
    Elkies28.K28Z011.datum050.translatedRoot Elkies28.K28Z011.datum051.translatedRoot Elkies28.K28Z011.datum052.translatedRoot
    Elkies28.K28Z011.datum050.exponent Elkies28.K28Z011.datum051.exponent Elkies28.K28Z011.datum052.exponent
    Elkies28.K28Z011.datum050.root Elkies28.K28Z011.datum051.root Elkies28.K28Z011.datum052.root
    58467 58468 58469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum050 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum050 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum050 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum051 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum051 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum051 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum052 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum052 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum052 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143379) =
      [(58467, 2), (58468, 2), (58469, 2)])

/-- Fully split scalar CSR row 143380, above 728723. -/
theorem row_143380 : ordinaryPi (FullData.A.row (143380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728723) := ⟨Elkies28.K28Z011.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143380 : Fin 149155) 728723
    Elkies28.K28Z011.datum055.translatedRoot Elkies28.K28Z011.datum056.translatedRoot Elkies28.K28Z011.datum057.translatedRoot
    Elkies28.K28Z011.datum055.exponent Elkies28.K28Z011.datum056.exponent Elkies28.K28Z011.datum057.exponent
    Elkies28.K28Z011.datum055.root Elkies28.K28Z011.datum056.root Elkies28.K28Z011.datum057.root
    58472 58473 58474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum055 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum055 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum055 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum056 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum056 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum056 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum057 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum057 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum057 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143380) =
      [(58472, 2), (58473, 2), (58474, 2)])

/-- Fully split scalar CSR row 143381, above 728731. -/
theorem row_143381 : ordinaryPi (FullData.A.row (143381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728731) := ⟨Elkies28.K28Z011.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143381 : Fin 149155) 728731
    Elkies28.K28Z011.datum059.translatedRoot Elkies28.K28Z011.datum060.translatedRoot Elkies28.K28Z011.datum061.translatedRoot
    Elkies28.K28Z011.datum059.exponent Elkies28.K28Z011.datum060.exponent Elkies28.K28Z011.datum061.exponent
    Elkies28.K28Z011.datum059.root Elkies28.K28Z011.datum060.root Elkies28.K28Z011.datum061.root
    58476 58477 58478
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum059 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum059 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum059 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum060 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum060 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum060 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum061 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum061 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum061 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58478, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143381) =
      [(58476, 2), (58477, 2), (58478, 2)])

/-- Fully split scalar CSR row 143382, above 728771. -/
theorem row_143382 : ordinaryPi (FullData.A.row (143382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728771) := ⟨Elkies28.K28Z011.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143382 : Fin 149155) 728771
    Elkies28.K28Z011.datum063.translatedRoot Elkies28.K28Z011.datum064.translatedRoot Elkies28.K28Z011.datum065.translatedRoot
    Elkies28.K28Z011.datum063.exponent Elkies28.K28Z011.datum064.exponent Elkies28.K28Z011.datum065.exponent
    Elkies28.K28Z011.datum063.root Elkies28.K28Z011.datum064.root Elkies28.K28Z011.datum065.root
    58480 58481 58482
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum063 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum063 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum063 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum064 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum064 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum064 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum065 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum065 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum065 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58482, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143382) =
      [(58480, 2), (58481, 2), (58482, 2)])

/-- Fully split scalar CSR row 143383, above 728831. -/
theorem row_143383 : ordinaryPi (FullData.A.row (143383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728831) := ⟨Elkies28.K28Z011.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143383 : Fin 149155) 728831
    Elkies28.K28Z011.datum067.translatedRoot Elkies28.K28Z011.datum068.translatedRoot Elkies28.K28Z011.datum069.translatedRoot
    Elkies28.K28Z011.datum067.exponent Elkies28.K28Z011.datum068.exponent Elkies28.K28Z011.datum069.exponent
    Elkies28.K28Z011.datum067.root Elkies28.K28Z011.datum068.root Elkies28.K28Z011.datum069.root
    58484 58485 58486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum067 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum067 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum067 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum068 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum068 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum068 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum069 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum069 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum069 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143383) =
      [(58484, 2), (58485, 2), (58486, 2)])

/-- Fully split scalar CSR row 143384, above 728839. -/
theorem row_143384 : ordinaryPi (FullData.A.row (143384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728839) := ⟨Elkies28.K28Z011.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143384 : Fin 149155) 728839
    Elkies28.K28Z011.datum071.translatedRoot Elkies28.K28Z011.datum072.translatedRoot Elkies28.K28Z011.datum073.translatedRoot
    Elkies28.K28Z011.datum071.exponent Elkies28.K28Z011.datum072.exponent Elkies28.K28Z011.datum073.exponent
    Elkies28.K28Z011.datum071.root Elkies28.K28Z011.datum072.root Elkies28.K28Z011.datum073.root
    58488 58489 58490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum071 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum071 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum071 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum072 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum072 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum072 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum073 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum073 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum073 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143384) =
      [(58488, 2), (58489, 2), (58490, 2)])

/-- Fully split scalar CSR row 143385, above 728891. -/
theorem row_143385 : ordinaryPi (FullData.A.row (143385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728891) := ⟨Elkies28.K28Z011.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143385 : Fin 149155) 728891
    Elkies28.K28Z011.datum076.translatedRoot Elkies28.K28Z011.datum077.translatedRoot Elkies28.K28Z011.datum078.translatedRoot
    Elkies28.K28Z011.datum076.exponent Elkies28.K28Z011.datum077.exponent Elkies28.K28Z011.datum078.exponent
    Elkies28.K28Z011.datum076.root Elkies28.K28Z011.datum077.root Elkies28.K28Z011.datum078.root
    58493 58494 58495
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum076 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum076 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum076 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum077 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum077 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum077 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum078 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum078 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum078 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58495, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143385) =
      [(58493, 2), (58494, 2), (58495, 2)])

/-- Fully split scalar CSR row 143386, above 728921. -/
theorem row_143386 : ordinaryPi (FullData.A.row (143386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728921) := ⟨Elkies28.K28Z011.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143386 : Fin 149155) 728921
    Elkies28.K28Z011.datum079.translatedRoot Elkies28.K28Z011.datum080.translatedRoot Elkies28.K28Z011.datum081.translatedRoot
    Elkies28.K28Z011.datum079.exponent Elkies28.K28Z011.datum080.exponent Elkies28.K28Z011.datum081.exponent
    Elkies28.K28Z011.datum079.root Elkies28.K28Z011.datum080.root Elkies28.K28Z011.datum081.root
    58496 58497 58498
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum079 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum079 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum079 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum080 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum080 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum080 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum081 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum081 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum081 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58498, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143386) =
      [(58496, 2), (58497, 2), (58498, 2)])

/-- Fully split scalar CSR row 143387, above 728993. -/
theorem row_143387 : ordinaryPi (FullData.A.row (143387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 728993) := ⟨Elkies28.K28Z011.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143387 : Fin 149155) 728993
    Elkies28.K28Z011.datum086.translatedRoot Elkies28.K28Z011.datum087.translatedRoot Elkies28.K28Z011.datum088.translatedRoot
    Elkies28.K28Z011.datum086.exponent Elkies28.K28Z011.datum087.exponent Elkies28.K28Z011.datum088.exponent
    Elkies28.K28Z011.datum086.root Elkies28.K28Z011.datum087.root Elkies28.K28Z011.datum088.root
    58503 58504 58505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum086 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum086 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum086 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum087 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum087 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum087 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum088 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum088 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum088 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143387) =
      [(58503, 2), (58504, 2), (58505, 2)])

/-- Fully split scalar CSR row 143388, above 729139. -/
theorem row_143388 : ordinaryPi (FullData.A.row (143388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 729139) := ⟨Elkies28.K28Z011.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143388 : Fin 149155) 729139
    Elkies28.K28Z011.datum094.translatedRoot Elkies28.K28Z011.datum095.translatedRoot Elkies28.K28Z011.datum096.translatedRoot
    Elkies28.K28Z011.datum094.exponent Elkies28.K28Z011.datum095.exponent Elkies28.K28Z011.datum096.exponent
    Elkies28.K28Z011.datum094.root Elkies28.K28Z011.datum095.root Elkies28.K28Z011.datum096.root
    58511 58512 58513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum094 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum094 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum094 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum095 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum095 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum095 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum096 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum096 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum096 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143388) =
      [(58511, 2), (58512, 2), (58513, 2)])

/-- Fully split scalar CSR row 143389, above 729271. -/
theorem row_143389 : ordinaryPi (FullData.A.row (143389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 729271) := ⟨Elkies28.K28Z011.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143389 : Fin 149155) 729271
    Elkies28.K28Z011.datum101.translatedRoot Elkies28.K28Z011.datum102.translatedRoot Elkies28.K28Z011.datum103.translatedRoot
    Elkies28.K28Z011.datum101.exponent Elkies28.K28Z011.datum102.exponent Elkies28.K28Z011.datum103.exponent
    Elkies28.K28Z011.datum101.root Elkies28.K28Z011.datum102.root Elkies28.K28Z011.datum103.root
    58518 58519 58520
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum101 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum101 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum101 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum102 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum102 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum102 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum103 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum103 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum103 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58520, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143389) =
      [(58518, 2), (58519, 2), (58520, 2)])

/-- Fully split scalar CSR row 143390, above 729329. -/
theorem row_143390 : ordinaryPi (FullData.A.row (143390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 729329) := ⟨Elkies28.K28Z011.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143390 : Fin 149155) 729329
    Elkies28.K28Z011.datum105.translatedRoot Elkies28.K28Z011.datum106.translatedRoot Elkies28.K28Z011.datum107.translatedRoot
    Elkies28.K28Z011.datum105.exponent Elkies28.K28Z011.datum106.exponent Elkies28.K28Z011.datum107.exponent
    Elkies28.K28Z011.datum105.root Elkies28.K28Z011.datum106.root Elkies28.K28Z011.datum107.root
    58522 58523 58524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum105 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum105 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum105 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum106 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum106 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum106 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum107 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum107 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum107 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143390) =
      [(58522, 2), (58523, 2), (58524, 2)])

/-- Fully split scalar CSR row 143391, above 729371. -/
theorem row_143391 : ordinaryPi (FullData.A.row (143391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 729371) := ⟨Elkies28.K28Z011.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143391 : Fin 149155) 729371
    Elkies28.K28Z011.datum111.translatedRoot Elkies28.K28Z011.datum112.translatedRoot Elkies28.K28Z011.datum113.translatedRoot
    Elkies28.K28Z011.datum111.exponent Elkies28.K28Z011.datum112.exponent Elkies28.K28Z011.datum113.exponent
    Elkies28.K28Z011.datum111.root Elkies28.K28Z011.datum112.root Elkies28.K28Z011.datum113.root
    58528 58529 58530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum111 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum111 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum111 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum112 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum112 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum112 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum113 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum113 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum113 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143391) =
      [(58528, 2), (58529, 2), (58530, 2)])

/-- Fully split scalar CSR row 143392, above 729373. -/
theorem row_143392 : ordinaryPi (FullData.A.row (143392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 729373) := ⟨Elkies28.K28Z011.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143392 : Fin 149155) 729373
    Elkies28.K28Z011.datum114.translatedRoot Elkies28.K28Z011.datum115.translatedRoot Elkies28.K28Z011.datum116.translatedRoot
    Elkies28.K28Z011.datum114.exponent Elkies28.K28Z011.datum115.exponent Elkies28.K28Z011.datum116.exponent
    Elkies28.K28Z011.datum114.root Elkies28.K28Z011.datum115.root Elkies28.K28Z011.datum116.root
    58531 58532 58533
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum114 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum114 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum114 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum115 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum115 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum115 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum116 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum116 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum116 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58533, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143392) =
      [(58531, 2), (58532, 2), (58533, 2)])

/-- Fully split scalar CSR row 143393, above 729473. -/
theorem row_143393 : ordinaryPi (FullData.A.row (143393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 729473) := ⟨Elkies28.K28Z011.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143393 : Fin 149155) 729473
    Elkies28.K28Z011.datum122.translatedRoot Elkies28.K28Z011.datum123.translatedRoot Elkies28.K28Z011.datum124.translatedRoot
    Elkies28.K28Z011.datum122.exponent Elkies28.K28Z011.datum123.exponent Elkies28.K28Z011.datum124.exponent
    Elkies28.K28Z011.datum122.root Elkies28.K28Z011.datum123.root Elkies28.K28Z011.datum124.root
    58539 58540 58541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum122 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum122 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum122 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum123 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum123 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum123 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum124 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum124 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum124 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143393) =
      [(58539, 2), (58540, 2), (58541, 2)])

/-- Fully split scalar CSR row 143394, above 729493. -/
theorem row_143394 : ordinaryPi (FullData.A.row (143394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 729493) := ⟨Elkies28.K28Z011.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143394 : Fin 149155) 729493
    Elkies28.K28Z011.datum125.translatedRoot Elkies28.K28Z011.datum126.translatedRoot Elkies28.K28Z011.datum127.translatedRoot
    Elkies28.K28Z011.datum125.exponent Elkies28.K28Z011.datum126.exponent Elkies28.K28Z011.datum127.exponent
    Elkies28.K28Z011.datum125.root Elkies28.K28Z011.datum126.root Elkies28.K28Z011.datum127.root
    58542 58543 58544
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum125 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum125 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum125 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum126 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum126 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum126 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum127 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum127 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum127 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58544, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143394) =
      [(58542, 2), (58543, 2), (58544, 2)])

/-- Fully split scalar CSR row 143395, above 729587. -/
theorem row_143395 : ordinaryPi (FullData.A.row (143395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 729587) := ⟨Elkies28.K28Z011.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143395 : Fin 149155) 729587
    Elkies28.K28Z011.datum134.translatedRoot Elkies28.K28Z011.datum135.translatedRoot Elkies28.K28Z011.datum136.translatedRoot
    Elkies28.K28Z011.datum134.exponent Elkies28.K28Z011.datum135.exponent Elkies28.K28Z011.datum136.exponent
    Elkies28.K28Z011.datum134.root Elkies28.K28Z011.datum135.root Elkies28.K28Z011.datum136.root
    58551 58552 58553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum134 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum134 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum134 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum135 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum135 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum135 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum136 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum136 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum136 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143395) =
      [(58551, 2), (58552, 2), (58553, 2)])

/-- Fully split scalar CSR row 143396, above 729607. -/
theorem row_143396 : ordinaryPi (FullData.A.row (143396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 729607) := ⟨Elkies28.K28Z011.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143396 : Fin 149155) 729607
    Elkies28.K28Z011.datum138.translatedRoot Elkies28.K28Z011.datum139.translatedRoot Elkies28.K28Z011.datum140.translatedRoot
    Elkies28.K28Z011.datum138.exponent Elkies28.K28Z011.datum139.exponent Elkies28.K28Z011.datum140.exponent
    Elkies28.K28Z011.datum138.root Elkies28.K28Z011.datum139.root Elkies28.K28Z011.datum140.root
    58555 58556 58557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum138 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum138 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum138 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum139 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum139 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum139 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum140 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum140 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum140 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143396) =
      [(58555, 2), (58556, 2), (58557, 2)])

/-- Fully split scalar CSR row 143397, above 729649. -/
theorem row_143397 : ordinaryPi (FullData.A.row (143397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 729649) := ⟨Elkies28.K28Z011.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143397 : Fin 149155) 729649
    Elkies28.K28Z011.datum144.translatedRoot Elkies28.K28Z011.datum145.translatedRoot Elkies28.K28Z011.datum146.translatedRoot
    Elkies28.K28Z011.datum144.exponent Elkies28.K28Z011.datum145.exponent Elkies28.K28Z011.datum146.exponent
    Elkies28.K28Z011.datum144.root Elkies28.K28Z011.datum145.root Elkies28.K28Z011.datum146.root
    58561 58562 58563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum144 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum144 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum144 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum145 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum145 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum145 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum146 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum146 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum146 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143397) =
      [(58561, 2), (58562, 2), (58563, 2)])

/-- Fully split scalar CSR row 143398, above 729713. -/
theorem row_143398 : ordinaryPi (FullData.A.row (143398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 729713) := ⟨Elkies28.K28Z011.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143398 : Fin 149155) 729713
    Elkies28.K28Z011.datum149.translatedRoot Elkies28.K28Z011.datum150.translatedRoot Elkies28.K28Z011.datum151.translatedRoot
    Elkies28.K28Z011.datum149.exponent Elkies28.K28Z011.datum150.exponent Elkies28.K28Z011.datum151.exponent
    Elkies28.K28Z011.datum149.root Elkies28.K28Z011.datum150.root Elkies28.K28Z011.datum151.root
    58566 58567 58568
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum149 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum149 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum149 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum150 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum150 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum150 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum151 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum151 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum151 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58568, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143398) =
      [(58566, 2), (58567, 2), (58568, 2)])

/-- Fully split scalar CSR row 143399, above 729851. -/
theorem row_143399 : ordinaryPi (FullData.A.row (143399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 729851) := ⟨Elkies28.K28Z011.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143399 : Fin 149155) 729851
    Elkies28.K28Z011.datum156.translatedRoot Elkies28.K28Z011.datum157.translatedRoot Elkies28.K28Z011.datum158.translatedRoot
    Elkies28.K28Z011.datum156.exponent Elkies28.K28Z011.datum157.exponent Elkies28.K28Z011.datum158.exponent
    Elkies28.K28Z011.datum156.root Elkies28.K28Z011.datum157.root Elkies28.K28Z011.datum158.root
    58573 58574 58575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum156 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum156 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum156 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum157 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum157 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum157 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum158 ∈ Elkies28.K28C292.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum158 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum158 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143399) =
      [(58573, 2), (58574, 2), (58575, 2)])

/-- Fully split scalar CSR row 143400, above 730589. -/
theorem row_143400 : ordinaryPi (FullData.A.row (143400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 730589) := ⟨Elkies28.K28Z011.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143400 : Fin 149155) 730589
    Elkies28.K28Z011.datum184.translatedRoot Elkies28.K28Z011.datum185.translatedRoot Elkies28.K28Z011.datum186.translatedRoot
    Elkies28.K28Z011.datum184.exponent Elkies28.K28Z011.datum185.exponent Elkies28.K28Z011.datum186.exponent
    Elkies28.K28Z011.datum184.root Elkies28.K28Z011.datum185.root Elkies28.K28Z011.datum186.root
    58601 58602 58603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum184 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum184 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum184 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum185 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum185 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum185 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum186 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum186 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum186 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143400) =
      [(58601, 2), (58602, 2), (58603, 2)])

/-- Fully split scalar CSR row 143401, above 730603. -/
theorem row_143401 : ordinaryPi (FullData.A.row (143401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 730603) := ⟨Elkies28.K28Z011.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143401 : Fin 149155) 730603
    Elkies28.K28Z011.datum188.translatedRoot Elkies28.K28Z011.datum189.translatedRoot Elkies28.K28Z011.datum190.translatedRoot
    Elkies28.K28Z011.datum188.exponent Elkies28.K28Z011.datum189.exponent Elkies28.K28Z011.datum190.exponent
    Elkies28.K28Z011.datum188.root Elkies28.K28Z011.datum189.root Elkies28.K28Z011.datum190.root
    58605 58606 58607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum188 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum188 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum188 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum189 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum189 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum189 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum190 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum190 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum190 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143401) =
      [(58605, 2), (58606, 2), (58607, 2)])

/-- Fully split scalar CSR row 143402, above 730633. -/
theorem row_143402 : ordinaryPi (FullData.A.row (143402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 730633) := ⟨Elkies28.K28Z011.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143402 : Fin 149155) 730633
    Elkies28.K28Z011.datum191.translatedRoot Elkies28.K28Z011.datum192.translatedRoot Elkies28.K28Z011.datum193.translatedRoot
    Elkies28.K28Z011.datum191.exponent Elkies28.K28Z011.datum192.exponent Elkies28.K28Z011.datum193.exponent
    Elkies28.K28Z011.datum191.root Elkies28.K28Z011.datum192.root Elkies28.K28Z011.datum193.root
    58608 58609 58610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum191 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum191 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum191 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum192 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum192 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum192 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum193 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum193 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum193 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143402) =
      [(58608, 2), (58609, 2), (58610, 2)])

/-- Fully split scalar CSR row 143403, above 730727. -/
theorem row_143403 : ordinaryPi (FullData.A.row (143403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 730727) := ⟨Elkies28.K28Z011.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143403 : Fin 149155) 730727
    Elkies28.K28Z011.datum197.translatedRoot Elkies28.K28Z011.datum198.translatedRoot Elkies28.K28Z011.datum199.translatedRoot
    Elkies28.K28Z011.datum197.exponent Elkies28.K28Z011.datum198.exponent Elkies28.K28Z011.datum199.exponent
    Elkies28.K28Z011.datum197.root Elkies28.K28Z011.datum198.root Elkies28.K28Z011.datum199.root
    58614 58615 58616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum197 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum197 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum197 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum198 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum198 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum198 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum199 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum199 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum199 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143403) =
      [(58614, 2), (58615, 2), (58616, 2)])

/-- Fully split scalar CSR row 143404, above 730777. -/
theorem row_143404 : ordinaryPi (FullData.A.row (143404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 730777) := ⟨Elkies28.K28Z011.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143404 : Fin 149155) 730777
    Elkies28.K28Z011.datum202.translatedRoot Elkies28.K28Z011.datum203.translatedRoot Elkies28.K28Z011.datum204.translatedRoot
    Elkies28.K28Z011.datum202.exponent Elkies28.K28Z011.datum203.exponent Elkies28.K28Z011.datum204.exponent
    Elkies28.K28Z011.datum202.root Elkies28.K28Z011.datum203.root Elkies28.K28Z011.datum204.root
    58619 58620 58621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum202 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum202 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum202 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum203 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum203 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum203 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum204 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum204 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum204 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143404) =
      [(58619, 2), (58620, 2), (58621, 2)])

/-- Fully split scalar CSR row 143405, above 730783. -/
theorem row_143405 : ordinaryPi (FullData.A.row (143405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 730783) := ⟨Elkies28.K28Z011.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143405 : Fin 149155) 730783
    Elkies28.K28Z011.datum205.translatedRoot Elkies28.K28Z011.datum206.translatedRoot Elkies28.K28Z011.datum207.translatedRoot
    Elkies28.K28Z011.datum205.exponent Elkies28.K28Z011.datum206.exponent Elkies28.K28Z011.datum207.exponent
    Elkies28.K28Z011.datum205.root Elkies28.K28Z011.datum206.root Elkies28.K28Z011.datum207.root
    58622 58623 58624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum205 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum205 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum205 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum206 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum206 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum206 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum207 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum207 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum207 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143405) =
      [(58622, 2), (58623, 2), (58624, 2)])

/-- Fully split scalar CSR row 143406, above 730889. -/
theorem row_143406 : ordinaryPi (FullData.A.row (143406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 730889) := ⟨Elkies28.K28Z011.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143406 : Fin 149155) 730889
    Elkies28.K28Z011.datum212.translatedRoot Elkies28.K28Z011.datum213.translatedRoot Elkies28.K28Z011.datum214.translatedRoot
    Elkies28.K28Z011.datum212.exponent Elkies28.K28Z011.datum213.exponent Elkies28.K28Z011.datum214.exponent
    Elkies28.K28Z011.datum212.root Elkies28.K28Z011.datum213.root Elkies28.K28Z011.datum214.root
    58629 58630 58631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum212 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum212 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum212 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum213 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum213 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum213 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum214 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum214 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum214 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143406) =
      [(58629, 2), (58630, 2), (58631, 2)])

/-- Fully split scalar CSR row 143407, above 730913. -/
theorem row_143407 : ordinaryPi (FullData.A.row (143407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 730913) := ⟨Elkies28.K28Z011.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143407 : Fin 149155) 730913
    Elkies28.K28Z011.datum217.translatedRoot Elkies28.K28Z011.datum218.translatedRoot Elkies28.K28Z011.datum219.translatedRoot
    Elkies28.K28Z011.datum217.exponent Elkies28.K28Z011.datum218.exponent Elkies28.K28Z011.datum219.exponent
    Elkies28.K28Z011.datum217.root Elkies28.K28Z011.datum218.root Elkies28.K28Z011.datum219.root
    58634 58635 58636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum217 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum217 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum217 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum218 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum218 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum218 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum219 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum219 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum219 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143407) =
      [(58634, 2), (58635, 2), (58636, 2)])

/-- Fully split scalar CSR row 143408, above 730973. -/
theorem row_143408 : ordinaryPi (FullData.A.row (143408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 730973) := ⟨Elkies28.K28Z011.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143408 : Fin 149155) 730973
    Elkies28.K28Z011.datum222.translatedRoot Elkies28.K28Z011.datum223.translatedRoot Elkies28.K28Z011.datum224.translatedRoot
    Elkies28.K28Z011.datum222.exponent Elkies28.K28Z011.datum223.exponent Elkies28.K28Z011.datum224.exponent
    Elkies28.K28Z011.datum222.root Elkies28.K28Z011.datum223.root Elkies28.K28Z011.datum224.root
    58639 58640 58641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum222 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum222 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum222 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum223 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum223 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum223 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum224 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum224 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum224 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143408) =
      [(58639, 2), (58640, 2), (58641, 2)])

/-- Fully split scalar CSR row 143409, above 731033. -/
theorem row_143409 : ordinaryPi (FullData.A.row (143409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731033) := ⟨Elkies28.K28Z011.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143409 : Fin 149155) 731033
    Elkies28.K28Z011.datum226.translatedRoot Elkies28.K28Z011.datum227.translatedRoot Elkies28.K28Z011.datum228.translatedRoot
    Elkies28.K28Z011.datum226.exponent Elkies28.K28Z011.datum227.exponent Elkies28.K28Z011.datum228.exponent
    Elkies28.K28Z011.datum226.root Elkies28.K28Z011.datum227.root Elkies28.K28Z011.datum228.root
    58643 58644 58645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum226 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum226 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum226 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum227 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum227 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum227 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum228 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum228 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum228 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143409) =
      [(58643, 2), (58644, 2), (58645, 2)])

/-- Fully split scalar CSR row 143410, above 731041. -/
theorem row_143410 : ordinaryPi (FullData.A.row (143410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731041) := ⟨Elkies28.K28Z011.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143410 : Fin 149155) 731041
    Elkies28.K28Z011.datum229.translatedRoot Elkies28.K28Z011.datum230.translatedRoot Elkies28.K28Z011.datum231.translatedRoot
    Elkies28.K28Z011.datum229.exponent Elkies28.K28Z011.datum230.exponent Elkies28.K28Z011.datum231.exponent
    Elkies28.K28Z011.datum229.root Elkies28.K28Z011.datum230.root Elkies28.K28Z011.datum231.root
    58646 58647 58648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum229 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum229 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum229 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum230 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum230 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum230 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum231 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum231 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum231 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143410) =
      [(58646, 2), (58647, 2), (58648, 2)])

/-- Fully split scalar CSR row 143411, above 731047. -/
theorem row_143411 : ordinaryPi (FullData.A.row (143411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731047) := ⟨Elkies28.K28Z011.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143411 : Fin 149155) 731047
    Elkies28.K28Z011.datum232.translatedRoot Elkies28.K28Z011.datum233.translatedRoot Elkies28.K28Z011.datum234.translatedRoot
    Elkies28.K28Z011.datum232.exponent Elkies28.K28Z011.datum233.exponent Elkies28.K28Z011.datum234.exponent
    Elkies28.K28Z011.datum232.root Elkies28.K28Z011.datum233.root Elkies28.K28Z011.datum234.root
    58649 58650 58651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum232 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum232 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum232 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum233 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum233 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum233 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum234 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum234 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum234 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143411) =
      [(58649, 2), (58650, 2), (58651, 2)])

/-- Fully split scalar CSR row 143412, above 731057. -/
theorem row_143412 : ordinaryPi (FullData.A.row (143412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731057) := ⟨Elkies28.K28Z011.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143412 : Fin 149155) 731057
    Elkies28.K28Z011.datum236.translatedRoot Elkies28.K28Z011.datum237.translatedRoot Elkies28.K28Z011.datum238.translatedRoot
    Elkies28.K28Z011.datum236.exponent Elkies28.K28Z011.datum237.exponent Elkies28.K28Z011.datum238.exponent
    Elkies28.K28Z011.datum236.root Elkies28.K28Z011.datum237.root Elkies28.K28Z011.datum238.root
    58653 58654 58655
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum236 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum236 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum236 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum237 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum237 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum237 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum238 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum238 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum238 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58655, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143412) =
      [(58653, 2), (58654, 2), (58655, 2)])

/-- Fully split scalar CSR row 143413, above 731117. -/
theorem row_143413 : ordinaryPi (FullData.A.row (143413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731117) := ⟨Elkies28.K28Z011.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143413 : Fin 149155) 731117
    Elkies28.K28Z011.datum239.translatedRoot Elkies28.K28Z011.datum240.translatedRoot Elkies28.K28Z011.datum241.translatedRoot
    Elkies28.K28Z011.datum239.exponent Elkies28.K28Z011.datum240.exponent Elkies28.K28Z011.datum241.exponent
    Elkies28.K28Z011.datum239.root Elkies28.K28Z011.datum240.root Elkies28.K28Z011.datum241.root
    58656 58657 58658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum239 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum239 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum239 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum240 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum240 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum240 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum241 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum241 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum241 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143413) =
      [(58656, 2), (58657, 2), (58658, 2)])

/-- Fully split scalar CSR row 143414, above 731219. -/
theorem row_143414 : ordinaryPi (FullData.A.row (143414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731219) := ⟨Elkies28.K28Z011.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143414 : Fin 149155) 731219
    Elkies28.K28Z011.datum245.translatedRoot Elkies28.K28Z011.datum246.translatedRoot Elkies28.K28Z011.datum247.translatedRoot
    Elkies28.K28Z011.datum245.exponent Elkies28.K28Z011.datum246.exponent Elkies28.K28Z011.datum247.exponent
    Elkies28.K28Z011.datum245.root Elkies28.K28Z011.datum246.root Elkies28.K28Z011.datum247.root
    58662 58663 58664
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum245 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum245 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum245 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum246 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum246 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum246 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum247 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum247 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum247 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58664, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143414) =
      [(58662, 2), (58663, 2), (58664, 2)])

/-- Fully split scalar CSR row 143415, above 731257. -/
theorem row_143415 : ordinaryPi (FullData.A.row (143415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731257) := ⟨Elkies28.K28Z011.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143415 : Fin 149155) 731257
    Elkies28.K28Z011.datum250.translatedRoot Elkies28.K28Z011.datum251.translatedRoot Elkies28.K28Z011.datum252.translatedRoot
    Elkies28.K28Z011.datum250.exponent Elkies28.K28Z011.datum251.exponent Elkies28.K28Z011.datum252.exponent
    Elkies28.K28Z011.datum250.root Elkies28.K28Z011.datum251.root Elkies28.K28Z011.datum252.root
    58667 58668 58669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum250 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum250 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum250 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum251 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum251 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum251 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum252 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum252 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum252 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143415) =
      [(58667, 2), (58668, 2), (58669, 2)])

/-- Fully split scalar CSR row 143416, above 731389. -/
theorem row_143416 : ordinaryPi (FullData.A.row (143416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731389) := ⟨Elkies28.K28Z011.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143416 : Fin 149155) 731389
    Elkies28.K28Z011.datum259.translatedRoot Elkies28.K28Z011.datum260.translatedRoot Elkies28.K28Z011.datum261.translatedRoot
    Elkies28.K28Z011.datum259.exponent Elkies28.K28Z011.datum260.exponent Elkies28.K28Z011.datum261.exponent
    Elkies28.K28Z011.datum259.root Elkies28.K28Z011.datum260.root Elkies28.K28Z011.datum261.root
    58676 58677 58678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum259 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum259 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum259 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum260 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum260 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum260 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum261 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum261 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum261 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143416) =
      [(58676, 2), (58677, 2), (58678, 2)])

/-- Fully split scalar CSR row 143417, above 731413. -/
theorem row_143417 : ordinaryPi (FullData.A.row (143417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731413) := ⟨Elkies28.K28Z011.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143417 : Fin 149155) 731413
    Elkies28.K28Z011.datum262.translatedRoot Elkies28.K28Z011.datum263.translatedRoot Elkies28.K28Z011.datum264.translatedRoot
    Elkies28.K28Z011.datum262.exponent Elkies28.K28Z011.datum263.exponent Elkies28.K28Z011.datum264.exponent
    Elkies28.K28Z011.datum262.root Elkies28.K28Z011.datum263.root Elkies28.K28Z011.datum264.root
    58679 58680 58681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum262 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum262 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum262 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum263 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum263 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum263 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum264 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum264 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum264 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143417) =
      [(58679, 2), (58680, 2), (58681, 2)])

/-- Fully split scalar CSR row 143418, above 731509. -/
theorem row_143418 : ordinaryPi (FullData.A.row (143418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731509) := ⟨Elkies28.K28Z011.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143418 : Fin 149155) 731509
    Elkies28.K28Z011.datum269.translatedRoot Elkies28.K28Z011.datum270.translatedRoot Elkies28.K28Z011.datum271.translatedRoot
    Elkies28.K28Z011.datum269.exponent Elkies28.K28Z011.datum270.exponent Elkies28.K28Z011.datum271.exponent
    Elkies28.K28Z011.datum269.root Elkies28.K28Z011.datum270.root Elkies28.K28Z011.datum271.root
    58686 58687 58688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum269 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum269 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum269 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum270 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum270 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum270 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum271 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum271 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum271 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143418) =
      [(58686, 2), (58687, 2), (58688, 2)])

/-- Fully split scalar CSR row 143419, above 731683. -/
theorem row_143419 : ordinaryPi (FullData.A.row (143419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731683) := ⟨Elkies28.K28Z011.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143419 : Fin 149155) 731683
    Elkies28.K28Z011.datum279.translatedRoot Elkies28.K28Z011.datum280.translatedRoot Elkies28.K28Z011.datum281.translatedRoot
    Elkies28.K28Z011.datum279.exponent Elkies28.K28Z011.datum280.exponent Elkies28.K28Z011.datum281.exponent
    Elkies28.K28Z011.datum279.root Elkies28.K28Z011.datum280.root Elkies28.K28Z011.datum281.root
    58696 58697 58698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum279 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum279 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum279 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum280 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum280 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum280 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum281 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum281 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum281 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143419) =
      [(58696, 2), (58697, 2), (58698, 2)])

/-- Fully split scalar CSR row 143420, above 731807. -/
theorem row_143420 : ordinaryPi (FullData.A.row (143420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731807) := ⟨Elkies28.K28Z011.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143420 : Fin 149155) 731807
    Elkies28.K28Z011.datum288.translatedRoot Elkies28.K28Z011.datum289.translatedRoot Elkies28.K28Z011.datum290.translatedRoot
    Elkies28.K28Z011.datum288.exponent Elkies28.K28Z011.datum289.exponent Elkies28.K28Z011.datum290.exponent
    Elkies28.K28Z011.datum288.root Elkies28.K28Z011.datum289.root Elkies28.K28Z011.datum290.root
    58705 58706 58707
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum288 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum288 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum288 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum289 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum289 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum289 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum290 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum290 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum290 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58707, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143420) =
      [(58705, 2), (58706, 2), (58707, 2)])

/-- Fully split scalar CSR row 143421, above 731893. -/
theorem row_143421 : ordinaryPi (FullData.A.row (143421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731893) := ⟨Elkies28.K28Z011.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143421 : Fin 149155) 731893
    Elkies28.K28Z011.datum295.translatedRoot Elkies28.K28Z011.datum296.translatedRoot Elkies28.K28Z011.datum297.translatedRoot
    Elkies28.K28Z011.datum295.exponent Elkies28.K28Z011.datum296.exponent Elkies28.K28Z011.datum297.exponent
    Elkies28.K28Z011.datum295.root Elkies28.K28Z011.datum296.root Elkies28.K28Z011.datum297.root
    58712 58713 58714
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum295 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum295 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum295 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum296 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum296 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum296 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum297 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum297 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum297 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58714, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143421) =
      [(58712, 2), (58713, 2), (58714, 2)])

/-- Fully split scalar CSR row 143422, above 731909. -/
theorem row_143422 : ordinaryPi (FullData.A.row (143422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731909) := ⟨Elkies28.K28Z011.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143422 : Fin 149155) 731909
    Elkies28.K28Z011.datum298.translatedRoot Elkies28.K28Z011.datum299.translatedRoot Elkies28.K28Z011.datum300.translatedRoot
    Elkies28.K28Z011.datum298.exponent Elkies28.K28Z011.datum299.exponent Elkies28.K28Z011.datum300.exponent
    Elkies28.K28Z011.datum298.root Elkies28.K28Z011.datum299.root Elkies28.K28Z011.datum300.root
    58715 58716 58717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum298 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum298 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum298 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum299 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum299 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum299 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum300 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum300 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum300 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143422) =
      [(58715, 2), (58716, 2), (58717, 2)])

/-- Fully split scalar CSR row 143423, above 731911. -/
theorem row_143423 : ordinaryPi (FullData.A.row (143423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 731911) := ⟨Elkies28.K28Z011.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143423 : Fin 149155) 731911
    Elkies28.K28Z011.datum301.translatedRoot Elkies28.K28Z011.datum302.translatedRoot Elkies28.K28Z011.datum303.translatedRoot
    Elkies28.K28Z011.datum301.exponent Elkies28.K28Z011.datum302.exponent Elkies28.K28Z011.datum303.exponent
    Elkies28.K28Z011.datum301.root Elkies28.K28Z011.datum302.root Elkies28.K28Z011.datum303.root
    58718 58719 58720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum301 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum301 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum301 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum302 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum302 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum302 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum303 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum303 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum303 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143423) =
      [(58718, 2), (58719, 2), (58720, 2)])

/-- Fully split scalar CSR row 143424, above 732023. -/
theorem row_143424 : ordinaryPi (FullData.A.row (143424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732023) := ⟨Elkies28.K28Z011.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143424 : Fin 149155) 732023
    Elkies28.K28Z011.datum307.translatedRoot Elkies28.K28Z011.datum308.translatedRoot Elkies28.K28Z011.datum309.translatedRoot
    Elkies28.K28Z011.datum307.exponent Elkies28.K28Z011.datum308.exponent Elkies28.K28Z011.datum309.exponent
    Elkies28.K28Z011.datum307.root Elkies28.K28Z011.datum308.root Elkies28.K28Z011.datum309.root
    58724 58725 58726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum307 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum307 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum307 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum308 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum308 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum308 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum309 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum309 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum309 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143424) =
      [(58724, 2), (58725, 2), (58726, 2)])

/-- Fully split scalar CSR row 143425, above 732079. -/
theorem row_143425 : ordinaryPi (FullData.A.row (143425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732079) := ⟨Elkies28.K28Z011.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143425 : Fin 149155) 732079
    Elkies28.K28Z011.datum312.translatedRoot Elkies28.K28Z011.datum313.translatedRoot Elkies28.K28Z011.datum314.translatedRoot
    Elkies28.K28Z011.datum312.exponent Elkies28.K28Z011.datum313.exponent Elkies28.K28Z011.datum314.exponent
    Elkies28.K28Z011.datum312.root Elkies28.K28Z011.datum313.root Elkies28.K28Z011.datum314.root
    58729 58730 58731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum312 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum312 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum312 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum313 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum313 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum313 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum314 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum314 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum314 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143425) =
      [(58729, 2), (58730, 2), (58731, 2)])

/-- Fully split scalar CSR row 143426, above 732191. -/
theorem row_143426 : ordinaryPi (FullData.A.row (143426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732191) := ⟨Elkies28.K28Z011.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143426 : Fin 149155) 732191
    Elkies28.K28Z011.datum320.translatedRoot Elkies28.K28Z011.datum321.translatedRoot Elkies28.K28Z011.datum322.translatedRoot
    Elkies28.K28Z011.datum320.exponent Elkies28.K28Z011.datum321.exponent Elkies28.K28Z011.datum322.exponent
    Elkies28.K28Z011.datum320.root Elkies28.K28Z011.datum321.root Elkies28.K28Z011.datum322.root
    58737 58738 58739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum320 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum320 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum320 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum321 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum321 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum321 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum322 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum322 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum322 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143426) =
      [(58737, 2), (58738, 2), (58739, 2)])

/-- Fully split scalar CSR row 143427, above 732217. -/
theorem row_143427 : ordinaryPi (FullData.A.row (143427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732217) := ⟨Elkies28.K28Z011.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143427 : Fin 149155) 732217
    Elkies28.K28Z011.datum325.translatedRoot Elkies28.K28Z011.datum326.translatedRoot Elkies28.K28Z011.datum327.translatedRoot
    Elkies28.K28Z011.datum325.exponent Elkies28.K28Z011.datum326.exponent Elkies28.K28Z011.datum327.exponent
    Elkies28.K28Z011.datum325.root Elkies28.K28Z011.datum326.root Elkies28.K28Z011.datum327.root
    58742 58743 58744
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum325 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum325 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum325 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum326 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum326 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum326 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum327 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum327 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum327 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58744, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143427) =
      [(58742, 2), (58743, 2), (58744, 2)])

/-- Fully split scalar CSR row 143428, above 732283. -/
theorem row_143428 : ordinaryPi (FullData.A.row (143428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732283) := ⟨Elkies28.K28Z011.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143428 : Fin 149155) 732283
    Elkies28.K28Z011.datum330.translatedRoot Elkies28.K28Z011.datum331.translatedRoot Elkies28.K28Z011.datum332.translatedRoot
    Elkies28.K28Z011.datum330.exponent Elkies28.K28Z011.datum331.exponent Elkies28.K28Z011.datum332.exponent
    Elkies28.K28Z011.datum330.root Elkies28.K28Z011.datum331.root Elkies28.K28Z011.datum332.root
    58747 58748 58749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum330 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum330 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum330 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum331 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum331 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum331 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum332 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum332 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum332 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143428) =
      [(58747, 2), (58748, 2), (58749, 2)])

/-- Fully split scalar CSR row 143429, above 732373. -/
theorem row_143429 : ordinaryPi (FullData.A.row (143429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732373) := ⟨Elkies28.K28Z011.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143429 : Fin 149155) 732373
    Elkies28.K28Z011.datum338.translatedRoot Elkies28.K28Z011.datum339.translatedRoot Elkies28.K28Z011.datum340.translatedRoot
    Elkies28.K28Z011.datum338.exponent Elkies28.K28Z011.datum339.exponent Elkies28.K28Z011.datum340.exponent
    Elkies28.K28Z011.datum338.root Elkies28.K28Z011.datum339.root Elkies28.K28Z011.datum340.root
    58755 58756 58757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum338 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum338 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum338 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum339 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum339 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum339 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum340 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum340 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum340 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143429) =
      [(58755, 2), (58756, 2), (58757, 2)])

/-- Fully split scalar CSR row 143430, above 732601. -/
theorem row_143430 : ordinaryPi (FullData.A.row (143430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732601) := ⟨Elkies28.K28Z011.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143430 : Fin 149155) 732601
    Elkies28.K28Z011.datum348.translatedRoot Elkies28.K28Z011.datum349.translatedRoot Elkies28.K28Z011.datum350.translatedRoot
    Elkies28.K28Z011.datum348.exponent Elkies28.K28Z011.datum349.exponent Elkies28.K28Z011.datum350.exponent
    Elkies28.K28Z011.datum348.root Elkies28.K28Z011.datum349.root Elkies28.K28Z011.datum350.root
    58765 58766 58767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum348 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum348 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum348 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum349 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum349 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum349 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum350 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum350 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum350 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143430) =
      [(58765, 2), (58766, 2), (58767, 2)])

/-- Fully split scalar CSR row 143431, above 732631. -/
theorem row_143431 : ordinaryPi (FullData.A.row (143431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732631) := ⟨Elkies28.K28Z011.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143431 : Fin 149155) 732631
    Elkies28.K28Z011.datum352.translatedRoot Elkies28.K28Z011.datum353.translatedRoot Elkies28.K28Z011.datum354.translatedRoot
    Elkies28.K28Z011.datum352.exponent Elkies28.K28Z011.datum353.exponent Elkies28.K28Z011.datum354.exponent
    Elkies28.K28Z011.datum352.root Elkies28.K28Z011.datum353.root Elkies28.K28Z011.datum354.root
    58769 58770 58771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum352 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum352 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum352 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum353 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum353 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum353 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum354 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum354 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum354 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143431) =
      [(58769, 2), (58770, 2), (58771, 2)])

/-- Fully split scalar CSR row 143432, above 732653. -/
theorem row_143432 : ordinaryPi (FullData.A.row (143432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732653) := ⟨Elkies28.K28Z011.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143432 : Fin 149155) 732653
    Elkies28.K28Z011.datum355.translatedRoot Elkies28.K28Z011.datum356.translatedRoot Elkies28.K28Z011.datum357.translatedRoot
    Elkies28.K28Z011.datum355.exponent Elkies28.K28Z011.datum356.exponent Elkies28.K28Z011.datum357.exponent
    Elkies28.K28Z011.datum355.root Elkies28.K28Z011.datum356.root Elkies28.K28Z011.datum357.root
    58772 58773 58774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum355 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum355 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum355 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum356 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum356 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum356 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum357 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum357 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum357 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143432) =
      [(58772, 2), (58773, 2), (58774, 2)])

/-- Fully split scalar CSR row 143433, above 732673. -/
theorem row_143433 : ordinaryPi (FullData.A.row (143433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732673) := ⟨Elkies28.K28Z011.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143433 : Fin 149155) 732673
    Elkies28.K28Z011.datum358.translatedRoot Elkies28.K28Z011.datum359.translatedRoot Elkies28.K28Z011.datum360.translatedRoot
    Elkies28.K28Z011.datum358.exponent Elkies28.K28Z011.datum359.exponent Elkies28.K28Z011.datum360.exponent
    Elkies28.K28Z011.datum358.root Elkies28.K28Z011.datum359.root Elkies28.K28Z011.datum360.root
    58775 58776 58777
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum358 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum358 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum358 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum359 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum359 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum359 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum360 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum360 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum360 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58777, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143433) =
      [(58775, 2), (58776, 2), (58777, 2)])

/-- Fully split scalar CSR row 143434, above 732703. -/
theorem row_143434 : ordinaryPi (FullData.A.row (143434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732703) := ⟨Elkies28.K28Z011.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143434 : Fin 149155) 732703
    Elkies28.K28Z011.datum362.translatedRoot Elkies28.K28Z011.datum363.translatedRoot Elkies28.K28Z011.datum364.translatedRoot
    Elkies28.K28Z011.datum362.exponent Elkies28.K28Z011.datum363.exponent Elkies28.K28Z011.datum364.exponent
    Elkies28.K28Z011.datum362.root Elkies28.K28Z011.datum363.root Elkies28.K28Z011.datum364.root
    58779 58780 58781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum362 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum362 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum362 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum363 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum363 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum363 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum364 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum364 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum364 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143434) =
      [(58779, 2), (58780, 2), (58781, 2)])

/-- Fully split scalar CSR row 143435, above 732749. -/
theorem row_143435 : ordinaryPi (FullData.A.row (143435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732749) := ⟨Elkies28.K28Z011.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143435 : Fin 149155) 732749
    Elkies28.K28Z011.datum366.translatedRoot Elkies28.K28Z011.datum367.translatedRoot Elkies28.K28Z011.datum368.translatedRoot
    Elkies28.K28Z011.datum366.exponent Elkies28.K28Z011.datum367.exponent Elkies28.K28Z011.datum368.exponent
    Elkies28.K28Z011.datum366.root Elkies28.K28Z011.datum367.root Elkies28.K28Z011.datum368.root
    58783 58784 58785
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum366 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum366 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum366 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum367 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum367 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum367 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum368 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum368 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum368 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58785, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143435) =
      [(58783, 2), (58784, 2), (58785, 2)])

/-- Fully split scalar CSR row 143436, above 732833. -/
theorem row_143436 : ordinaryPi (FullData.A.row (143436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732833) := ⟨Elkies28.K28Z011.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143436 : Fin 149155) 732833
    Elkies28.K28Z011.datum372.translatedRoot Elkies28.K28Z011.datum373.translatedRoot Elkies28.K28Z011.datum374.translatedRoot
    Elkies28.K28Z011.datum372.exponent Elkies28.K28Z011.datum373.exponent Elkies28.K28Z011.datum374.exponent
    Elkies28.K28Z011.datum372.root Elkies28.K28Z011.datum373.root Elkies28.K28Z011.datum374.root
    58789 58790 58791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum372 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum372 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum372 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum373 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum373 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum373 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum374 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum374 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum374 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143436) =
      [(58789, 2), (58790, 2), (58791, 2)])

/-- Fully split scalar CSR row 143437, above 732863. -/
theorem row_143437 : ordinaryPi (FullData.A.row (143437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732863) := ⟨Elkies28.K28Z011.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143437 : Fin 149155) 732863
    Elkies28.K28Z011.datum375.translatedRoot Elkies28.K28Z011.datum376.translatedRoot Elkies28.K28Z011.datum377.translatedRoot
    Elkies28.K28Z011.datum375.exponent Elkies28.K28Z011.datum376.exponent Elkies28.K28Z011.datum377.exponent
    Elkies28.K28Z011.datum375.root Elkies28.K28Z011.datum376.root Elkies28.K28Z011.datum377.root
    58792 58793 58794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum375 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum375 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum375 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum376 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum376 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum376 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum377 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum377 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum377 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143437) =
      [(58792, 2), (58793, 2), (58794, 2)])

/-- Fully split scalar CSR row 143438, above 732911. -/
theorem row_143438 : ordinaryPi (FullData.A.row (143438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732911) := ⟨Elkies28.K28Z011.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143438 : Fin 149155) 732911
    Elkies28.K28Z011.datum379.translatedRoot Elkies28.K28Z011.datum380.translatedRoot Elkies28.K28Z011.datum381.translatedRoot
    Elkies28.K28Z011.datum379.exponent Elkies28.K28Z011.datum380.exponent Elkies28.K28Z011.datum381.exponent
    Elkies28.K28Z011.datum379.root Elkies28.K28Z011.datum380.root Elkies28.K28Z011.datum381.root
    58796 58797 58798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum379 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum379 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum379 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum380 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum380 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum380 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum381 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum381 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum381 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143438) =
      [(58796, 2), (58797, 2), (58798, 2)])

/-- Fully split scalar CSR row 143439, above 732923. -/
theorem row_143439 : ordinaryPi (FullData.A.row (143439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 732923) := ⟨Elkies28.K28Z011.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143439 : Fin 149155) 732923
    Elkies28.K28Z011.datum382.translatedRoot Elkies28.K28Z011.datum383.translatedRoot Elkies28.K28Z011.datum384.translatedRoot
    Elkies28.K28Z011.datum382.exponent Elkies28.K28Z011.datum383.exponent Elkies28.K28Z011.datum384.exponent
    Elkies28.K28Z011.datum382.root Elkies28.K28Z011.datum383.root Elkies28.K28Z011.datum384.root
    58799 58800 58801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum382 ∈ Elkies28.K28C293.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum382 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum382 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum383 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum383 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum383 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum384 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum384 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum384 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143439) =
      [(58799, 2), (58800, 2), (58801, 2)])

/-- Fully split scalar CSR row 143440, above 733097. -/
theorem row_143440 : ordinaryPi (FullData.A.row (143440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 733097) := ⟨Elkies28.K28Z011.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143440 : Fin 149155) 733097
    Elkies28.K28Z011.datum390.translatedRoot Elkies28.K28Z011.datum391.translatedRoot Elkies28.K28Z011.datum392.translatedRoot
    Elkies28.K28Z011.datum390.exponent Elkies28.K28Z011.datum391.exponent Elkies28.K28Z011.datum392.exponent
    Elkies28.K28Z011.datum390.root Elkies28.K28Z011.datum391.root Elkies28.K28Z011.datum392.root
    58807 58808 58809
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum390 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum390 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum390 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum391 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum391 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum391 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum392 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum392 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum392 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58809, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143440) =
      [(58807, 2), (58808, 2), (58809, 2)])

/-- Fully split scalar CSR row 143441, above 733141. -/
theorem row_143441 : ordinaryPi (FullData.A.row (143441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 733141) := ⟨Elkies28.K28Z011.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143441 : Fin 149155) 733141
    Elkies28.K28Z011.datum397.translatedRoot Elkies28.K28Z011.datum398.translatedRoot Elkies28.K28Z011.datum399.translatedRoot
    Elkies28.K28Z011.datum397.exponent Elkies28.K28Z011.datum398.exponent Elkies28.K28Z011.datum399.exponent
    Elkies28.K28Z011.datum397.root Elkies28.K28Z011.datum398.root Elkies28.K28Z011.datum399.root
    58814 58815 58816
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum397 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum397 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum397 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum398 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum398 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum398 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum399 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum399 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum399 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58816, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143441) =
      [(58814, 2), (58815, 2), (58816, 2)])

/-- Fully split scalar CSR row 143442, above 733169. -/
theorem row_143442 : ordinaryPi (FullData.A.row (143442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 733169) := ⟨Elkies28.K28Z011.datum402.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143442 : Fin 149155) 733169
    Elkies28.K28Z011.datum402.translatedRoot Elkies28.K28Z011.datum403.translatedRoot Elkies28.K28Z011.datum404.translatedRoot
    Elkies28.K28Z011.datum402.exponent Elkies28.K28Z011.datum403.exponent Elkies28.K28Z011.datum404.exponent
    Elkies28.K28Z011.datum402.root Elkies28.K28Z011.datum403.root Elkies28.K28Z011.datum404.root
    58819 58820 58821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum402 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum402 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum402 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum403 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum403 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum403 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum404 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum404 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum404 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143442) =
      [(58819, 2), (58820, 2), (58821, 2)])

/-- Fully split scalar CSR row 143443, above 733339. -/
theorem row_143443 : ordinaryPi (FullData.A.row (143443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 733339) := ⟨Elkies28.K28Z011.datum413.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143443 : Fin 149155) 733339
    Elkies28.K28Z011.datum413.translatedRoot Elkies28.K28Z011.datum414.translatedRoot Elkies28.K28Z011.datum415.translatedRoot
    Elkies28.K28Z011.datum413.exponent Elkies28.K28Z011.datum414.exponent Elkies28.K28Z011.datum415.exponent
    Elkies28.K28Z011.datum413.root Elkies28.K28Z011.datum414.root Elkies28.K28Z011.datum415.root
    58830 58831 58832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum413 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum413 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum413 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum414 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum414 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum414 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum414 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum414 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum415 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum415 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum415 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143443) =
      [(58830, 2), (58831, 2), (58832, 2)])

/-- Fully split scalar CSR row 143444, above 733409. -/
theorem row_143444 : ordinaryPi (FullData.A.row (143444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 733409) := ⟨Elkies28.K28Z011.datum420.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143444 : Fin 149155) 733409
    Elkies28.K28Z011.datum420.translatedRoot Elkies28.K28Z011.datum421.translatedRoot Elkies28.K28Z011.datum422.translatedRoot
    Elkies28.K28Z011.datum420.exponent Elkies28.K28Z011.datum421.exponent Elkies28.K28Z011.datum422.exponent
    Elkies28.K28Z011.datum420.root Elkies28.K28Z011.datum421.root Elkies28.K28Z011.datum422.root
    58837 58838 58839
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum420 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum420 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum420 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum421 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum421 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum421 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum422 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum422 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum422 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58839, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143444) =
      [(58837, 2), (58838, 2), (58839, 2)])

/-- Fully split scalar CSR row 143445, above 733519. -/
theorem row_143445 : ordinaryPi (FullData.A.row (143445 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 733519) := ⟨Elkies28.K28Z011.datum426.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143445 : Fin 149155) 733519
    Elkies28.K28Z011.datum426.translatedRoot Elkies28.K28Z011.datum427.translatedRoot Elkies28.K28Z011.datum428.translatedRoot
    Elkies28.K28Z011.datum426.exponent Elkies28.K28Z011.datum427.exponent Elkies28.K28Z011.datum428.exponent
    Elkies28.K28Z011.datum426.root Elkies28.K28Z011.datum427.root Elkies28.K28Z011.datum428.root
    58843 58844 58845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum426 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum426 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum426 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum427 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum427 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum427 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum428 ∈ Elkies28.K28C294.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum428 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum428 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143445) =
      [(58843, 2), (58844, 2), (58845, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
