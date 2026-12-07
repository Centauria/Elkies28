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
/-- Fully split scalar CSR row 133945, above 15361. -/
theorem row_133945 : ordinaryPi (FullData.A.row (133945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 15361) := ⟨Elkies28.K28R008.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133945 : Fin 149155) 15361
    Elkies28.K28R008.datum173.translatedRoot Elkies28.K28R008.datum174.translatedRoot Elkies28.K28R008.datum175.translatedRoot
    Elkies28.K28R008.datum173.exponent Elkies28.K28R008.datum174.exponent Elkies28.K28R008.datum175.exponent
    Elkies28.K28R008.datum173.root Elkies28.K28R008.datum174.root Elkies28.K28R008.datum175.root
    1788 1789 1790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum173 ∈ Elkies28.K28C008.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum173 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R008.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum174 ∈ Elkies28.K28C008.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum174 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R008.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum175 ∈ Elkies28.K28C008.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum175 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R008.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133945) =
      [(1788, 2), (1789, 2), (1790, 2)])

/-- Fully split scalar CSR row 133946, above 15413. -/
theorem row_133946 : ordinaryPi (FullData.A.row (133946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 15413) := ⟨Elkies28.K28R008.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133946 : Fin 149155) 15413
    Elkies28.K28R008.datum178.translatedRoot Elkies28.K28R008.datum179.translatedRoot Elkies28.K28R008.datum180.translatedRoot
    Elkies28.K28R008.datum178.exponent Elkies28.K28R008.datum179.exponent Elkies28.K28R008.datum180.exponent
    Elkies28.K28R008.datum178.root Elkies28.K28R008.datum179.root Elkies28.K28R008.datum180.root
    1793 1794 1795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum178 ∈ Elkies28.K28C008.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum178 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R008.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum179 ∈ Elkies28.K28C008.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum179 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R008.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum180 ∈ Elkies28.K28C008.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum180 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R008.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133946) =
      [(1793, 2), (1794, 2), (1795, 2)])

/-- Fully split scalar CSR row 133947, above 15527. -/
theorem row_133947 : ordinaryPi (FullData.A.row (133947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 15527) := ⟨Elkies28.K28R008.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133947 : Fin 149155) 15527
    Elkies28.K28R008.datum188.translatedRoot Elkies28.K28R008.datum189.translatedRoot Elkies28.K28R008.datum190.translatedRoot
    Elkies28.K28R008.datum188.exponent Elkies28.K28R008.datum189.exponent Elkies28.K28R008.datum190.exponent
    Elkies28.K28R008.datum188.root Elkies28.K28R008.datum189.root Elkies28.K28R008.datum190.root
    1803 1804 1805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum188 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum188 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R008.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum189 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum189 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R008.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum190 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum190 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R008.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133947) =
      [(1803, 2), (1804, 2), (1805, 2)])

/-- Fully split scalar CSR row 133948, above 15727. -/
theorem row_133948 : ordinaryPi (FullData.A.row (133948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 15727) := ⟨Elkies28.K28R009.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133948 : Fin 149155) 15727
    Elkies28.K28R009.datum004.translatedRoot Elkies28.K28R009.datum005.translatedRoot Elkies28.K28R009.datum006.translatedRoot
    Elkies28.K28R009.datum004.exponent Elkies28.K28R009.datum005.exponent Elkies28.K28R009.datum006.exponent
    Elkies28.K28R009.datum004.root Elkies28.K28R009.datum005.root Elkies28.K28R009.datum006.root
    1819 1820 1821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum004 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum004 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum005 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum005 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum006 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum006 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133948) =
      [(1819, 2), (1820, 2), (1821, 2)])

/-- Fully split scalar CSR row 133949, above 15731. -/
theorem row_133949 : ordinaryPi (FullData.A.row (133949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 15731) := ⟨Elkies28.K28R009.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133949 : Fin 149155) 15731
    Elkies28.K28R009.datum007.translatedRoot Elkies28.K28R009.datum008.translatedRoot Elkies28.K28R009.datum009.translatedRoot
    Elkies28.K28R009.datum007.exponent Elkies28.K28R009.datum008.exponent Elkies28.K28R009.datum009.exponent
    Elkies28.K28R009.datum007.root Elkies28.K28R009.datum008.root Elkies28.K28R009.datum009.root
    1822 1823 1824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum007 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum007 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum008 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum008 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum009 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum009 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133949) =
      [(1822, 2), (1823, 2), (1824, 2)])

/-- Fully split scalar CSR row 133950, above 15739. -/
theorem row_133950 : ordinaryPi (FullData.A.row (133950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 15739) := ⟨Elkies28.K28R009.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133950 : Fin 149155) 15739
    Elkies28.K28R009.datum012.translatedRoot Elkies28.K28R009.datum013.translatedRoot Elkies28.K28R009.datum014.translatedRoot
    Elkies28.K28R009.datum012.exponent Elkies28.K28R009.datum013.exponent Elkies28.K28R009.datum014.exponent
    Elkies28.K28R009.datum012.root Elkies28.K28R009.datum013.root Elkies28.K28R009.datum014.root
    1827 1828 1829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum012 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum012 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum013 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum013 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum014 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum014 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133950) =
      [(1827, 2), (1828, 2), (1829, 2)])

/-- Fully split scalar CSR row 133951, above 15787. -/
theorem row_133951 : ordinaryPi (FullData.A.row (133951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 15787) := ⟨Elkies28.K28R009.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133951 : Fin 149155) 15787
    Elkies28.K28R009.datum019.translatedRoot Elkies28.K28R009.datum020.translatedRoot Elkies28.K28R009.datum021.translatedRoot
    Elkies28.K28R009.datum019.exponent Elkies28.K28R009.datum020.exponent Elkies28.K28R009.datum021.exponent
    Elkies28.K28R009.datum019.root Elkies28.K28R009.datum020.root Elkies28.K28R009.datum021.root
    1834 1835 1836
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum019 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum019 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum020 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum020 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum021 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum021 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1836, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133951) =
      [(1834, 2), (1835, 2), (1836, 2)])

/-- Fully split scalar CSR row 133952, above 15973. -/
theorem row_133952 : ordinaryPi (FullData.A.row (133952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 15973) := ⟨Elkies28.K28R009.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133952 : Fin 149155) 15973
    Elkies28.K28R009.datum036.translatedRoot Elkies28.K28R009.datum037.translatedRoot Elkies28.K28R009.datum038.translatedRoot
    Elkies28.K28R009.datum036.exponent Elkies28.K28R009.datum037.exponent Elkies28.K28R009.datum038.exponent
    Elkies28.K28R009.datum036.root Elkies28.K28R009.datum037.root Elkies28.K28R009.datum038.root
    1851 1852 1853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum036 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum036 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum037 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum037 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum038 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum038 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133952) =
      [(1851, 2), (1852, 2), (1853, 2)])

/-- Fully split scalar CSR row 133953, above 15991. -/
theorem row_133953 : ordinaryPi (FullData.A.row (133953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 15991) := ⟨Elkies28.K28R009.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133953 : Fin 149155) 15991
    Elkies28.K28R009.datum039.translatedRoot Elkies28.K28R009.datum040.translatedRoot Elkies28.K28R009.datum041.translatedRoot
    Elkies28.K28R009.datum039.exponent Elkies28.K28R009.datum040.exponent Elkies28.K28R009.datum041.exponent
    Elkies28.K28R009.datum039.root Elkies28.K28R009.datum040.root Elkies28.K28R009.datum041.root
    1854 1855 1856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum039 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum039 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum040 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum040 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum041 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum041 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133953) =
      [(1854, 2), (1855, 2), (1856, 2)])

/-- Fully split scalar CSR row 133954, above 16067. -/
theorem row_133954 : ordinaryPi (FullData.A.row (133954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16067) := ⟨Elkies28.K28R009.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133954 : Fin 149155) 16067
    Elkies28.K28R009.datum044.translatedRoot Elkies28.K28R009.datum045.translatedRoot Elkies28.K28R009.datum046.translatedRoot
    Elkies28.K28R009.datum044.exponent Elkies28.K28R009.datum045.exponent Elkies28.K28R009.datum046.exponent
    Elkies28.K28R009.datum044.root Elkies28.K28R009.datum045.root Elkies28.K28R009.datum046.root
    1859 1860 1861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum044 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum044 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum045 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum045 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum046 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum046 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133954) =
      [(1859, 2), (1860, 2), (1861, 2)])

/-- Fully split scalar CSR row 133955, above 16127. -/
theorem row_133955 : ordinaryPi (FullData.A.row (133955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16127) := ⟨Elkies28.K28R009.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133955 : Fin 149155) 16127
    Elkies28.K28R009.datum049.translatedRoot Elkies28.K28R009.datum050.translatedRoot Elkies28.K28R009.datum051.translatedRoot
    Elkies28.K28R009.datum049.exponent Elkies28.K28R009.datum050.exponent Elkies28.K28R009.datum051.exponent
    Elkies28.K28R009.datum049.root Elkies28.K28R009.datum050.root Elkies28.K28R009.datum051.root
    1864 1865 1866
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum049 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum049 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum050 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum050 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum051 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum051 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1866, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133955) =
      [(1864, 2), (1865, 2), (1866, 2)])

/-- Fully split scalar CSR row 133956, above 16223. -/
theorem row_133956 : ordinaryPi (FullData.A.row (133956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16223) := ⟨Elkies28.K28R009.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133956 : Fin 149155) 16223
    Elkies28.K28R009.datum058.translatedRoot Elkies28.K28R009.datum059.translatedRoot Elkies28.K28R009.datum060.translatedRoot
    Elkies28.K28R009.datum058.exponent Elkies28.K28R009.datum059.exponent Elkies28.K28R009.datum060.exponent
    Elkies28.K28R009.datum058.root Elkies28.K28R009.datum059.root Elkies28.K28R009.datum060.root
    1873 1874 1875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum058 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum058 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum059 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum059 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum060 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum060 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133956) =
      [(1873, 2), (1874, 2), (1875, 2)])

/-- Fully split scalar CSR row 133957, above 16267. -/
theorem row_133957 : ordinaryPi (FullData.A.row (133957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16267) := ⟨Elkies28.K28R009.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133957 : Fin 149155) 16267
    Elkies28.K28R009.datum063.translatedRoot Elkies28.K28R009.datum064.translatedRoot Elkies28.K28R009.datum065.translatedRoot
    Elkies28.K28R009.datum063.exponent Elkies28.K28R009.datum064.exponent Elkies28.K28R009.datum065.exponent
    Elkies28.K28R009.datum063.root Elkies28.K28R009.datum064.root Elkies28.K28R009.datum065.root
    1878 1879 1880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum063 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum063 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum064 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum064 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum065 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum065 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133957) =
      [(1878, 2), (1879, 2), (1880, 2)])

/-- Fully split scalar CSR row 133958, above 16339. -/
theorem row_133958 : ordinaryPi (FullData.A.row (133958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16339) := ⟨Elkies28.K28R009.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133958 : Fin 149155) 16339
    Elkies28.K28R009.datum067.translatedRoot Elkies28.K28R009.datum068.translatedRoot Elkies28.K28R009.datum069.translatedRoot
    Elkies28.K28R009.datum067.exponent Elkies28.K28R009.datum068.exponent Elkies28.K28R009.datum069.exponent
    Elkies28.K28R009.datum067.root Elkies28.K28R009.datum068.root Elkies28.K28R009.datum069.root
    1882 1883 1884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum067 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum067 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum068 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum068 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum069 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum069 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133958) =
      [(1882, 2), (1883, 2), (1884, 2)])

/-- Fully split scalar CSR row 133959, above 16381. -/
theorem row_133959 : ordinaryPi (FullData.A.row (133959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16381) := ⟨Elkies28.K28R009.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133959 : Fin 149155) 16381
    Elkies28.K28R009.datum074.translatedRoot Elkies28.K28R009.datum075.translatedRoot Elkies28.K28R009.datum076.translatedRoot
    Elkies28.K28R009.datum074.exponent Elkies28.K28R009.datum075.exponent Elkies28.K28R009.datum076.exponent
    Elkies28.K28R009.datum074.root Elkies28.K28R009.datum075.root Elkies28.K28R009.datum076.root
    1889 1890 1891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum074 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum074 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum075 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum075 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum076 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum076 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133959) =
      [(1889, 2), (1890, 2), (1891, 2)])

/-- Fully split scalar CSR row 133960, above 16433. -/
theorem row_133960 : ordinaryPi (FullData.A.row (133960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16433) := ⟨Elkies28.K28R009.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133960 : Fin 149155) 16433
    Elkies28.K28R009.datum080.translatedRoot Elkies28.K28R009.datum081.translatedRoot Elkies28.K28R009.datum082.translatedRoot
    Elkies28.K28R009.datum080.exponent Elkies28.K28R009.datum081.exponent Elkies28.K28R009.datum082.exponent
    Elkies28.K28R009.datum080.root Elkies28.K28R009.datum081.root Elkies28.K28R009.datum082.root
    1895 1896 1897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum080 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum080 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum081 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum081 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum082 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum082 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133960) =
      [(1895, 2), (1896, 2), (1897, 2)])

/-- Fully split scalar CSR row 133961, above 16477. -/
theorem row_133961 : ordinaryPi (FullData.A.row (133961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16477) := ⟨Elkies28.K28R009.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133961 : Fin 149155) 16477
    Elkies28.K28R009.datum086.translatedRoot Elkies28.K28R009.datum087.translatedRoot Elkies28.K28R009.datum088.translatedRoot
    Elkies28.K28R009.datum086.exponent Elkies28.K28R009.datum087.exponent Elkies28.K28R009.datum088.exponent
    Elkies28.K28R009.datum086.root Elkies28.K28R009.datum087.root Elkies28.K28R009.datum088.root
    1901 1902 1903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum086 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum086 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum087 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum087 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum088 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum088 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133961) =
      [(1901, 2), (1902, 2), (1903, 2)])

/-- Fully split scalar CSR row 133962, above 16553. -/
theorem row_133962 : ordinaryPi (FullData.A.row (133962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16553) := ⟨Elkies28.K28R009.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133962 : Fin 149155) 16553
    Elkies28.K28R009.datum094.translatedRoot Elkies28.K28R009.datum095.translatedRoot Elkies28.K28R009.datum096.translatedRoot
    Elkies28.K28R009.datum094.exponent Elkies28.K28R009.datum095.exponent Elkies28.K28R009.datum096.exponent
    Elkies28.K28R009.datum094.root Elkies28.K28R009.datum095.root Elkies28.K28R009.datum096.root
    1909 1910 1911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum094 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum094 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum095 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum095 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum096 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum096 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133962) =
      [(1909, 2), (1910, 2), (1911, 2)])

/-- Fully split scalar CSR row 133963, above 16607. -/
theorem row_133963 : ordinaryPi (FullData.A.row (133963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16607) := ⟨Elkies28.K28R009.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133963 : Fin 149155) 16607
    Elkies28.K28R009.datum101.translatedRoot Elkies28.K28R009.datum102.translatedRoot Elkies28.K28R009.datum103.translatedRoot
    Elkies28.K28R009.datum101.exponent Elkies28.K28R009.datum102.exponent Elkies28.K28R009.datum103.exponent
    Elkies28.K28R009.datum101.root Elkies28.K28R009.datum102.root Elkies28.K28R009.datum103.root
    1916 1917 1918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum101 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum101 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum103 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum103 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133963) =
      [(1916, 2), (1917, 2), (1918, 2)])

/-- Fully split scalar CSR row 133964, above 16673. -/
theorem row_133964 : ordinaryPi (FullData.A.row (133964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16673) := ⟨Elkies28.K28R009.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133964 : Fin 149155) 16673
    Elkies28.K28R009.datum110.translatedRoot Elkies28.K28R009.datum111.translatedRoot Elkies28.K28R009.datum112.translatedRoot
    Elkies28.K28R009.datum110.exponent Elkies28.K28R009.datum111.exponent Elkies28.K28R009.datum112.exponent
    Elkies28.K28R009.datum110.root Elkies28.K28R009.datum111.root Elkies28.K28R009.datum112.root
    1925 1926 1927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum110 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum110 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum111 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum111 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum112 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum112 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133964) =
      [(1925, 2), (1926, 2), (1927, 2)])

/-- Fully split scalar CSR row 133965, above 16693. -/
theorem row_133965 : ordinaryPi (FullData.A.row (133965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16693) := ⟨Elkies28.K28R009.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133965 : Fin 149155) 16693
    Elkies28.K28R009.datum113.translatedRoot Elkies28.K28R009.datum114.translatedRoot Elkies28.K28R009.datum115.translatedRoot
    Elkies28.K28R009.datum113.exponent Elkies28.K28R009.datum114.exponent Elkies28.K28R009.datum115.exponent
    Elkies28.K28R009.datum113.root Elkies28.K28R009.datum114.root Elkies28.K28R009.datum115.root
    1928 1929 1930
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum113 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum113 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum114 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum114 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum115 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum115 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1930, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133965) =
      [(1928, 2), (1929, 2), (1930, 2)])

/-- Fully split scalar CSR row 133966, above 16699. -/
theorem row_133966 : ordinaryPi (FullData.A.row (133966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16699) := ⟨Elkies28.K28R009.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133966 : Fin 149155) 16699
    Elkies28.K28R009.datum116.translatedRoot Elkies28.K28R009.datum117.translatedRoot Elkies28.K28R009.datum118.translatedRoot
    Elkies28.K28R009.datum116.exponent Elkies28.K28R009.datum117.exponent Elkies28.K28R009.datum118.exponent
    Elkies28.K28R009.datum116.root Elkies28.K28R009.datum117.root Elkies28.K28R009.datum118.root
    1931 1932 1933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum116 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum116 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum117 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum117 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum118 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum118 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133966) =
      [(1931, 2), (1932, 2), (1933, 2)])

/-- Fully split scalar CSR row 133967, above 16811. -/
theorem row_133967 : ordinaryPi (FullData.A.row (133967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16811) := ⟨Elkies28.K28R009.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133967 : Fin 149155) 16811
    Elkies28.K28R009.datum124.translatedRoot Elkies28.K28R009.datum125.translatedRoot Elkies28.K28R009.datum126.translatedRoot
    Elkies28.K28R009.datum124.exponent Elkies28.K28R009.datum125.exponent Elkies28.K28R009.datum126.exponent
    Elkies28.K28R009.datum124.root Elkies28.K28R009.datum125.root Elkies28.K28R009.datum126.root
    1939 1940 1941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum124 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum124 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum125 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum125 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum126 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum126 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133967) =
      [(1939, 2), (1940, 2), (1941, 2)])

/-- Fully split scalar CSR row 133968, above 16931. -/
theorem row_133968 : ordinaryPi (FullData.A.row (133968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16931) := ⟨Elkies28.K28R009.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133968 : Fin 149155) 16931
    Elkies28.K28R009.datum132.translatedRoot Elkies28.K28R009.datum133.translatedRoot Elkies28.K28R009.datum134.translatedRoot
    Elkies28.K28R009.datum132.exponent Elkies28.K28R009.datum133.exponent Elkies28.K28R009.datum134.exponent
    Elkies28.K28R009.datum132.root Elkies28.K28R009.datum133.root Elkies28.K28R009.datum134.root
    1947 1948 1949
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum132 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum132 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum133 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum133 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum134 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum134 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1949, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133968) =
      [(1947, 2), (1948, 2), (1949, 2)])

/-- Fully split scalar CSR row 133969, above 16979. -/
theorem row_133969 : ordinaryPi (FullData.A.row (133969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16979) := ⟨Elkies28.K28R009.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133969 : Fin 149155) 16979
    Elkies28.K28R009.datum137.translatedRoot Elkies28.K28R009.datum138.translatedRoot Elkies28.K28R009.datum139.translatedRoot
    Elkies28.K28R009.datum137.exponent Elkies28.K28R009.datum138.exponent Elkies28.K28R009.datum139.exponent
    Elkies28.K28R009.datum137.root Elkies28.K28R009.datum138.root Elkies28.K28R009.datum139.root
    1952 1953 1954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum137 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum137 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum138 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum138 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum139 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum139 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133969) =
      [(1952, 2), (1953, 2), (1954, 2)])

/-- Fully split scalar CSR row 133970, above 16993. -/
theorem row_133970 : ordinaryPi (FullData.A.row (133970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 16993) := ⟨Elkies28.K28R009.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133970 : Fin 149155) 16993
    Elkies28.K28R009.datum142.translatedRoot Elkies28.K28R009.datum143.translatedRoot Elkies28.K28R009.datum144.translatedRoot
    Elkies28.K28R009.datum142.exponent Elkies28.K28R009.datum143.exponent Elkies28.K28R009.datum144.exponent
    Elkies28.K28R009.datum142.root Elkies28.K28R009.datum143.root Elkies28.K28R009.datum144.root
    1957 1958 1959
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum142 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum142 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum143 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum143 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum144 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum144 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1959, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133970) =
      [(1957, 2), (1958, 2), (1959, 2)])

/-- Fully split scalar CSR row 133971, above 17029. -/
theorem row_133971 : ordinaryPi (FullData.A.row (133971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17029) := ⟨Elkies28.K28R009.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133971 : Fin 149155) 17029
    Elkies28.K28R009.datum147.translatedRoot Elkies28.K28R009.datum148.translatedRoot Elkies28.K28R009.datum149.translatedRoot
    Elkies28.K28R009.datum147.exponent Elkies28.K28R009.datum148.exponent Elkies28.K28R009.datum149.exponent
    Elkies28.K28R009.datum147.root Elkies28.K28R009.datum148.root Elkies28.K28R009.datum149.root
    1962 1963 1964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum147 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum147 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum148 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum148 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum149 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum149 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133971) =
      [(1962, 2), (1963, 2), (1964, 2)])

/-- Fully split scalar CSR row 133972, above 17077. -/
theorem row_133972 : ordinaryPi (FullData.A.row (133972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17077) := ⟨Elkies28.K28R009.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133972 : Fin 149155) 17077
    Elkies28.K28R009.datum153.translatedRoot Elkies28.K28R009.datum154.translatedRoot Elkies28.K28R009.datum155.translatedRoot
    Elkies28.K28R009.datum153.exponent Elkies28.K28R009.datum154.exponent Elkies28.K28R009.datum155.exponent
    Elkies28.K28R009.datum153.root Elkies28.K28R009.datum154.root Elkies28.K28R009.datum155.root
    1968 1969 1970
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum153 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum153 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum154 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum154 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum155 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum155 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1970, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133972) =
      [(1968, 2), (1969, 2), (1970, 2)])

/-- Fully split scalar CSR row 133973, above 17183. -/
theorem row_133973 : ordinaryPi (FullData.A.row (133973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17183) := ⟨Elkies28.K28R009.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133973 : Fin 149155) 17183
    Elkies28.K28R009.datum162.translatedRoot Elkies28.K28R009.datum163.translatedRoot Elkies28.K28R009.datum164.translatedRoot
    Elkies28.K28R009.datum162.exponent Elkies28.K28R009.datum163.exponent Elkies28.K28R009.datum164.exponent
    Elkies28.K28R009.datum162.root Elkies28.K28R009.datum163.root Elkies28.K28R009.datum164.root
    1977 1978 1979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum162 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum162 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum163 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum163 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum164 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum164 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133973) =
      [(1977, 2), (1978, 2), (1979, 2)])

/-- Fully split scalar CSR row 133974, above 17231. -/
theorem row_133974 : ordinaryPi (FullData.A.row (133974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17231) := ⟨Elkies28.K28R009.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133974 : Fin 149155) 17231
    Elkies28.K28R009.datum168.translatedRoot Elkies28.K28R009.datum169.translatedRoot Elkies28.K28R009.datum170.translatedRoot
    Elkies28.K28R009.datum168.exponent Elkies28.K28R009.datum169.exponent Elkies28.K28R009.datum170.exponent
    Elkies28.K28R009.datum168.root Elkies28.K28R009.datum169.root Elkies28.K28R009.datum170.root
    1983 1984 1985
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum168 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum168 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum169 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum169 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum170 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum170 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1985, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133974) =
      [(1983, 2), (1984, 2), (1985, 2)])

/-- Fully split scalar CSR row 133975, above 17333. -/
theorem row_133975 : ordinaryPi (FullData.A.row (133975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17333) := ⟨Elkies28.K28R009.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133975 : Fin 149155) 17333
    Elkies28.K28R009.datum176.translatedRoot Elkies28.K28R009.datum177.translatedRoot Elkies28.K28R009.datum178.translatedRoot
    Elkies28.K28R009.datum176.exponent Elkies28.K28R009.datum177.exponent Elkies28.K28R009.datum178.exponent
    Elkies28.K28R009.datum176.root Elkies28.K28R009.datum177.root Elkies28.K28R009.datum178.root
    1991 1992 1993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum176 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum176 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum177 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum177 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum178 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum178 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133975) =
      [(1991, 2), (1992, 2), (1993, 2)])

/-- Fully split scalar CSR row 133976, above 17387. -/
theorem row_133976 : ordinaryPi (FullData.A.row (133976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17387) := ⟨Elkies28.K28R009.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133976 : Fin 149155) 17387
    Elkies28.K28R009.datum182.translatedRoot Elkies28.K28R009.datum183.translatedRoot Elkies28.K28R009.datum184.translatedRoot
    Elkies28.K28R009.datum182.exponent Elkies28.K28R009.datum183.exponent Elkies28.K28R009.datum184.exponent
    Elkies28.K28R009.datum182.root Elkies28.K28R009.datum183.root Elkies28.K28R009.datum184.root
    1997 1998 1999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum182 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum182 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum183 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum183 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum184 ∈ Elkies28.K28C009.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum184 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨1999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133976) =
      [(1997, 2), (1998, 2), (1999, 2)])

/-- Fully split scalar CSR row 133977, above 17443. -/
theorem row_133977 : ordinaryPi (FullData.A.row (133977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17443) := ⟨Elkies28.K28R009.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133977 : Fin 149155) 17443
    Elkies28.K28R009.datum189.translatedRoot Elkies28.K28R009.datum190.translatedRoot Elkies28.K28R009.datum191.translatedRoot
    Elkies28.K28R009.datum189.exponent Elkies28.K28R009.datum190.exponent Elkies28.K28R009.datum191.exponent
    Elkies28.K28R009.datum189.root Elkies28.K28R009.datum190.root Elkies28.K28R009.datum191.root
    2004 2005 2006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum189 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum189 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum190 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum190 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum191 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum191 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133977) =
      [(2004, 2), (2005, 2), (2006, 2)])

/-- Fully split scalar CSR row 133978, above 17483. -/
theorem row_133978 : ordinaryPi (FullData.A.row (133978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17483) := ⟨Elkies28.K28R009.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133978 : Fin 149155) 17483
    Elkies28.K28R009.datum195.translatedRoot Elkies28.K28R009.datum196.translatedRoot Elkies28.K28R009.datum197.translatedRoot
    Elkies28.K28R009.datum195.exponent Elkies28.K28R009.datum196.exponent Elkies28.K28R009.datum197.exponent
    Elkies28.K28R009.datum195.root Elkies28.K28R009.datum196.root Elkies28.K28R009.datum197.root
    2010 2011 2012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum195 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum195 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum196 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum196 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum197 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum197 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133978) =
      [(2010, 2), (2011, 2), (2012, 2)])

/-- Fully split scalar CSR row 133979, above 17579. -/
theorem row_133979 : ordinaryPi (FullData.A.row (133979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17579) := ⟨Elkies28.K28R010.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133979 : Fin 149155) 17579
    Elkies28.K28R010.datum006.translatedRoot Elkies28.K28R010.datum007.translatedRoot Elkies28.K28R010.datum008.translatedRoot
    Elkies28.K28R010.datum006.exponent Elkies28.K28R010.datum007.exponent Elkies28.K28R010.datum008.exponent
    Elkies28.K28R010.datum006.root Elkies28.K28R010.datum007.root Elkies28.K28R010.datum008.root
    2021 2022 2023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum006 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum006 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum007 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum007 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum008 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum008 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133979) =
      [(2021, 2), (2022, 2), (2023, 2)])

/-- Fully split scalar CSR row 133980, above 17597. -/
theorem row_133980 : ordinaryPi (FullData.A.row (133980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17597) := ⟨Elkies28.K28R010.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133980 : Fin 149155) 17597
    Elkies28.K28R010.datum009.translatedRoot Elkies28.K28R010.datum010.translatedRoot Elkies28.K28R010.datum011.translatedRoot
    Elkies28.K28R010.datum009.exponent Elkies28.K28R010.datum010.exponent Elkies28.K28R010.datum011.exponent
    Elkies28.K28R010.datum009.root Elkies28.K28R010.datum010.root Elkies28.K28R010.datum011.root
    2024 2025 2026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum009 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum009 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum010 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum010 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum011 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum011 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133980) =
      [(2024, 2), (2025, 2), (2026, 2)])

/-- Fully split scalar CSR row 133981, above 17599. -/
theorem row_133981 : ordinaryPi (FullData.A.row (133981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17599) := ⟨Elkies28.K28R010.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133981 : Fin 149155) 17599
    Elkies28.K28R010.datum012.translatedRoot Elkies28.K28R010.datum013.translatedRoot Elkies28.K28R010.datum014.translatedRoot
    Elkies28.K28R010.datum012.exponent Elkies28.K28R010.datum013.exponent Elkies28.K28R010.datum014.exponent
    Elkies28.K28R010.datum012.root Elkies28.K28R010.datum013.root Elkies28.K28R010.datum014.root
    2027 2028 2029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum012 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum012 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum013 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum013 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum014 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum014 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133981) =
      [(2027, 2), (2028, 2), (2029, 2)])

/-- Fully split scalar CSR row 133982, above 17609. -/
theorem row_133982 : ordinaryPi (FullData.A.row (133982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17609) := ⟨Elkies28.K28R010.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133982 : Fin 149155) 17609
    Elkies28.K28R010.datum015.translatedRoot Elkies28.K28R010.datum016.translatedRoot Elkies28.K28R010.datum017.translatedRoot
    Elkies28.K28R010.datum015.exponent Elkies28.K28R010.datum016.exponent Elkies28.K28R010.datum017.exponent
    Elkies28.K28R010.datum015.root Elkies28.K28R010.datum016.root Elkies28.K28R010.datum017.root
    2030 2031 2032
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum015 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum015 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum016 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum016 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum017 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum017 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2032, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133982) =
      [(2030, 2), (2031, 2), (2032, 2)])

/-- Fully split scalar CSR row 133983, above 17713. -/
theorem row_133983 : ordinaryPi (FullData.A.row (133983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17713) := ⟨Elkies28.K28R010.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133983 : Fin 149155) 17713
    Elkies28.K28R010.datum021.translatedRoot Elkies28.K28R010.datum022.translatedRoot Elkies28.K28R010.datum023.translatedRoot
    Elkies28.K28R010.datum021.exponent Elkies28.K28R010.datum022.exponent Elkies28.K28R010.datum023.exponent
    Elkies28.K28R010.datum021.root Elkies28.K28R010.datum022.root Elkies28.K28R010.datum023.root
    2036 2037 2038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum021 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum021 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum022 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum022 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum023 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum023 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133983) =
      [(2036, 2), (2037, 2), (2038, 2)])

/-- Fully split scalar CSR row 133984, above 17791. -/
theorem row_133984 : ordinaryPi (FullData.A.row (133984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17791) := ⟨Elkies28.K28R010.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133984 : Fin 149155) 17791
    Elkies28.K28R010.datum030.translatedRoot Elkies28.K28R010.datum031.translatedRoot Elkies28.K28R010.datum032.translatedRoot
    Elkies28.K28R010.datum030.exponent Elkies28.K28R010.datum031.exponent Elkies28.K28R010.datum032.exponent
    Elkies28.K28R010.datum030.root Elkies28.K28R010.datum031.root Elkies28.K28R010.datum032.root
    2045 2046 2047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum030 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum030 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum031 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum031 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum032 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum032 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133984) =
      [(2045, 2), (2046, 2), (2047, 2)])

/-- Fully split scalar CSR row 133985, above 17863. -/
theorem row_133985 : ordinaryPi (FullData.A.row (133985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17863) := ⟨Elkies28.K28R010.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133985 : Fin 149155) 17863
    Elkies28.K28R010.datum036.translatedRoot Elkies28.K28R010.datum037.translatedRoot Elkies28.K28R010.datum038.translatedRoot
    Elkies28.K28R010.datum036.exponent Elkies28.K28R010.datum037.exponent Elkies28.K28R010.datum038.exponent
    Elkies28.K28R010.datum036.root Elkies28.K28R010.datum037.root Elkies28.K28R010.datum038.root
    2051 2052 2053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum036 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum036 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum037 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum037 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum038 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum038 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133985) =
      [(2051, 2), (2052, 2), (2053, 2)])

/-- Fully split scalar CSR row 133986, above 17891. -/
theorem row_133986 : ordinaryPi (FullData.A.row (133986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17891) := ⟨Elkies28.K28R010.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133986 : Fin 149155) 17891
    Elkies28.K28R010.datum039.translatedRoot Elkies28.K28R010.datum040.translatedRoot Elkies28.K28R010.datum041.translatedRoot
    Elkies28.K28R010.datum039.exponent Elkies28.K28R010.datum040.exponent Elkies28.K28R010.datum041.exponent
    Elkies28.K28R010.datum039.root Elkies28.K28R010.datum040.root Elkies28.K28R010.datum041.root
    2054 2055 2056
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum039 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum039 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum040 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum040 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum041 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum041 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2056, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133986) =
      [(2054, 2), (2055, 2), (2056, 2)])

/-- Fully split scalar CSR row 133987, above 17903. -/
theorem row_133987 : ordinaryPi (FullData.A.row (133987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17903) := ⟨Elkies28.K28R010.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133987 : Fin 149155) 17903
    Elkies28.K28R010.datum042.translatedRoot Elkies28.K28R010.datum043.translatedRoot Elkies28.K28R010.datum044.translatedRoot
    Elkies28.K28R010.datum042.exponent Elkies28.K28R010.datum043.exponent Elkies28.K28R010.datum044.exponent
    Elkies28.K28R010.datum042.root Elkies28.K28R010.datum043.root Elkies28.K28R010.datum044.root
    2057 2058 2059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum042 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum042 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum043 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum043 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum044 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum044 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133987) =
      [(2057, 2), (2058, 2), (2059, 2)])

/-- Fully split scalar CSR row 133988, above 17909. -/
theorem row_133988 : ordinaryPi (FullData.A.row (133988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17909) := ⟨Elkies28.K28R010.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133988 : Fin 149155) 17909
    Elkies28.K28R010.datum045.translatedRoot Elkies28.K28R010.datum046.translatedRoot Elkies28.K28R010.datum047.translatedRoot
    Elkies28.K28R010.datum045.exponent Elkies28.K28R010.datum046.exponent Elkies28.K28R010.datum047.exponent
    Elkies28.K28R010.datum045.root Elkies28.K28R010.datum046.root Elkies28.K28R010.datum047.root
    2060 2061 2062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum045 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum045 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum046 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum046 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum047 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum047 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133988) =
      [(2060, 2), (2061, 2), (2062, 2)])

/-- Fully split scalar CSR row 133989, above 17921. -/
theorem row_133989 : ordinaryPi (FullData.A.row (133989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17921) := ⟨Elkies28.K28R010.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133989 : Fin 149155) 17921
    Elkies28.K28R010.datum049.translatedRoot Elkies28.K28R010.datum050.translatedRoot Elkies28.K28R010.datum051.translatedRoot
    Elkies28.K28R010.datum049.exponent Elkies28.K28R010.datum050.exponent Elkies28.K28R010.datum051.exponent
    Elkies28.K28R010.datum049.root Elkies28.K28R010.datum050.root Elkies28.K28R010.datum051.root
    2064 2065 2066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum049 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum049 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum050 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum050 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum051 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum051 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133989) =
      [(2064, 2), (2065, 2), (2066, 2)])

/-- Fully split scalar CSR row 133990, above 17977. -/
theorem row_133990 : ordinaryPi (FullData.A.row (133990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 17977) := ⟨Elkies28.K28R010.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133990 : Fin 149155) 17977
    Elkies28.K28R010.datum054.translatedRoot Elkies28.K28R010.datum055.translatedRoot Elkies28.K28R010.datum056.translatedRoot
    Elkies28.K28R010.datum054.exponent Elkies28.K28R010.datum055.exponent Elkies28.K28R010.datum056.exponent
    Elkies28.K28R010.datum054.root Elkies28.K28R010.datum055.root Elkies28.K28R010.datum056.root
    2069 2070 2071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum054 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum054 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum055 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum055 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum056 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum056 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133990) =
      [(2069, 2), (2070, 2), (2071, 2)])

/-- Fully split scalar CSR row 133991, above 18041. -/
theorem row_133991 : ordinaryPi (FullData.A.row (133991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18041) := ⟨Elkies28.K28R010.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133991 : Fin 149155) 18041
    Elkies28.K28R010.datum058.translatedRoot Elkies28.K28R010.datum059.translatedRoot Elkies28.K28R010.datum060.translatedRoot
    Elkies28.K28R010.datum058.exponent Elkies28.K28R010.datum059.exponent Elkies28.K28R010.datum060.exponent
    Elkies28.K28R010.datum058.root Elkies28.K28R010.datum059.root Elkies28.K28R010.datum060.root
    2073 2074 2075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum058 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum058 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum059 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum059 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum060 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum060 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133991) =
      [(2073, 2), (2074, 2), (2075, 2)])

/-- Fully split scalar CSR row 133992, above 18043. -/
theorem row_133992 : ordinaryPi (FullData.A.row (133992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18043) := ⟨Elkies28.K28R010.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133992 : Fin 149155) 18043
    Elkies28.K28R010.datum061.translatedRoot Elkies28.K28R010.datum062.translatedRoot Elkies28.K28R010.datum063.translatedRoot
    Elkies28.K28R010.datum061.exponent Elkies28.K28R010.datum062.exponent Elkies28.K28R010.datum063.exponent
    Elkies28.K28R010.datum061.root Elkies28.K28R010.datum062.root Elkies28.K28R010.datum063.root
    2076 2077 2078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum061 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum061 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum062 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum062 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum063 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum063 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133992) =
      [(2076, 2), (2077, 2), (2078, 2)])

/-- Fully split scalar CSR row 133993, above 18097. -/
theorem row_133993 : ordinaryPi (FullData.A.row (133993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18097) := ⟨Elkies28.K28R010.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133993 : Fin 149155) 18097
    Elkies28.K28R010.datum066.translatedRoot Elkies28.K28R010.datum067.translatedRoot Elkies28.K28R010.datum068.translatedRoot
    Elkies28.K28R010.datum066.exponent Elkies28.K28R010.datum067.exponent Elkies28.K28R010.datum068.exponent
    Elkies28.K28R010.datum066.root Elkies28.K28R010.datum067.root Elkies28.K28R010.datum068.root
    2081 2082 2083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum066 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum066 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum067 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum067 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum068 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum068 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133993) =
      [(2081, 2), (2082, 2), (2083, 2)])

/-- Fully split scalar CSR row 133994, above 18229. -/
theorem row_133994 : ordinaryPi (FullData.A.row (133994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18229) := ⟨Elkies28.K28R010.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133994 : Fin 149155) 18229
    Elkies28.K28R010.datum076.translatedRoot Elkies28.K28R010.datum077.translatedRoot Elkies28.K28R010.datum078.translatedRoot
    Elkies28.K28R010.datum076.exponent Elkies28.K28R010.datum077.exponent Elkies28.K28R010.datum078.exponent
    Elkies28.K28R010.datum076.root Elkies28.K28R010.datum077.root Elkies28.K28R010.datum078.root
    2091 2092 2093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum076 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum076 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum077 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum077 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum078 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum078 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133994) =
      [(2091, 2), (2092, 2), (2093, 2)])

/-- Fully split scalar CSR row 133995, above 18287. -/
theorem row_133995 : ordinaryPi (FullData.A.row (133995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18287) := ⟨Elkies28.K28R010.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133995 : Fin 149155) 18287
    Elkies28.K28R010.datum084.translatedRoot Elkies28.K28R010.datum085.translatedRoot Elkies28.K28R010.datum086.translatedRoot
    Elkies28.K28R010.datum084.exponent Elkies28.K28R010.datum085.exponent Elkies28.K28R010.datum086.exponent
    Elkies28.K28R010.datum084.root Elkies28.K28R010.datum085.root Elkies28.K28R010.datum086.root
    2099 2100 2101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum084 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum084 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum085 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum085 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum086 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum086 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133995) =
      [(2099, 2), (2100, 2), (2101, 2)])

/-- Fully split scalar CSR row 133996, above 18329. -/
theorem row_133996 : ordinaryPi (FullData.A.row (133996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18329) := ⟨Elkies28.K28R010.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133996 : Fin 149155) 18329
    Elkies28.K28R010.datum089.translatedRoot Elkies28.K28R010.datum090.translatedRoot Elkies28.K28R010.datum091.translatedRoot
    Elkies28.K28R010.datum089.exponent Elkies28.K28R010.datum090.exponent Elkies28.K28R010.datum091.exponent
    Elkies28.K28R010.datum089.root Elkies28.K28R010.datum090.root Elkies28.K28R010.datum091.root
    2104 2105 2106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum089 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum089 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum090 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum090 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum091 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum091 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133996) =
      [(2104, 2), (2105, 2), (2106, 2)])

/-- Fully split scalar CSR row 133997, above 18397. -/
theorem row_133997 : ordinaryPi (FullData.A.row (133997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18397) := ⟨Elkies28.K28R010.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133997 : Fin 149155) 18397
    Elkies28.K28R010.datum094.translatedRoot Elkies28.K28R010.datum095.translatedRoot Elkies28.K28R010.datum096.translatedRoot
    Elkies28.K28R010.datum094.exponent Elkies28.K28R010.datum095.exponent Elkies28.K28R010.datum096.exponent
    Elkies28.K28R010.datum094.root Elkies28.K28R010.datum095.root Elkies28.K28R010.datum096.root
    2109 2110 2111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum094 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum094 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum095 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum095 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum096 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum096 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133997) =
      [(2109, 2), (2110, 2), (2111, 2)])

/-- Fully split scalar CSR row 133998, above 18521. -/
theorem row_133998 : ordinaryPi (FullData.A.row (133998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18521) := ⟨Elkies28.K28R010.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133998 : Fin 149155) 18521
    Elkies28.K28R010.datum102.translatedRoot Elkies28.K28R010.datum103.translatedRoot Elkies28.K28R010.datum104.translatedRoot
    Elkies28.K28R010.datum102.exponent Elkies28.K28R010.datum103.exponent Elkies28.K28R010.datum104.exponent
    Elkies28.K28R010.datum102.root Elkies28.K28R010.datum103.root Elkies28.K28R010.datum104.root
    2117 2118 2119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum102 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum102 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum103 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum103 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum104 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum104 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133998) =
      [(2117, 2), (2118, 2), (2119, 2)])

/-- Fully split scalar CSR row 133999, above 18617. -/
theorem row_133999 : ordinaryPi (FullData.A.row (133999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18617) := ⟨Elkies28.K28R010.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (133999 : Fin 149155) 18617
    Elkies28.K28R010.datum109.translatedRoot Elkies28.K28R010.datum110.translatedRoot Elkies28.K28R010.datum111.translatedRoot
    Elkies28.K28R010.datum109.exponent Elkies28.K28R010.datum110.exponent Elkies28.K28R010.datum111.exponent
    Elkies28.K28R010.datum109.root Elkies28.K28R010.datum110.root Elkies28.K28R010.datum111.root
    2124 2125 2126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum109 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum109 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum110 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum110 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum111 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum111 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 133999) =
      [(2124, 2), (2125, 2), (2126, 2)])

/-- Fully split scalar CSR row 134000, above 18749. -/
theorem row_134000 : ordinaryPi (FullData.A.row (134000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18749) := ⟨Elkies28.K28R010.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134000 : Fin 149155) 18749
    Elkies28.K28R010.datum119.translatedRoot Elkies28.K28R010.datum120.translatedRoot Elkies28.K28R010.datum121.translatedRoot
    Elkies28.K28R010.datum119.exponent Elkies28.K28R010.datum120.exponent Elkies28.K28R010.datum121.exponent
    Elkies28.K28R010.datum119.root Elkies28.K28R010.datum120.root Elkies28.K28R010.datum121.root
    2134 2135 2136
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum119 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum119 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum120 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum120 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum121 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum121 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2136, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134000) =
      [(2134, 2), (2135, 2), (2136, 2)])

/-- Fully split scalar CSR row 134001, above 18773. -/
theorem row_134001 : ordinaryPi (FullData.A.row (134001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18773) := ⟨Elkies28.K28R010.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134001 : Fin 149155) 18773
    Elkies28.K28R010.datum123.translatedRoot Elkies28.K28R010.datum124.translatedRoot Elkies28.K28R010.datum125.translatedRoot
    Elkies28.K28R010.datum123.exponent Elkies28.K28R010.datum124.exponent Elkies28.K28R010.datum125.exponent
    Elkies28.K28R010.datum123.root Elkies28.K28R010.datum124.root Elkies28.K28R010.datum125.root
    2138 2139 2140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum123 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum123 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum124 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum124 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum125 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum125 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134001) =
      [(2138, 2), (2139, 2), (2140, 2)])

/-- Fully split scalar CSR row 134002, above 18859. -/
theorem row_134002 : ordinaryPi (FullData.A.row (134002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18859) := ⟨Elkies28.K28R010.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134002 : Fin 149155) 18859
    Elkies28.K28R010.datum128.translatedRoot Elkies28.K28R010.datum129.translatedRoot Elkies28.K28R010.datum130.translatedRoot
    Elkies28.K28R010.datum128.exponent Elkies28.K28R010.datum129.exponent Elkies28.K28R010.datum130.exponent
    Elkies28.K28R010.datum128.root Elkies28.K28R010.datum129.root Elkies28.K28R010.datum130.root
    2143 2144 2145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum128 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum128 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum129 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum129 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum130 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum130 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134002) =
      [(2143, 2), (2144, 2), (2145, 2)])

/-- Fully split scalar CSR row 134003, above 18973. -/
theorem row_134003 : ordinaryPi (FullData.A.row (134003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 18973) := ⟨Elkies28.K28R010.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134003 : Fin 149155) 18973
    Elkies28.K28R010.datum137.translatedRoot Elkies28.K28R010.datum138.translatedRoot Elkies28.K28R010.datum139.translatedRoot
    Elkies28.K28R010.datum137.exponent Elkies28.K28R010.datum138.exponent Elkies28.K28R010.datum139.exponent
    Elkies28.K28R010.datum137.root Elkies28.K28R010.datum138.root Elkies28.K28R010.datum139.root
    2152 2153 2154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum137 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum137 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum138 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum138 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum139 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum139 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134003) =
      [(2152, 2), (2153, 2), (2154, 2)])

/-- Fully split scalar CSR row 134004, above 19037. -/
theorem row_134004 : ordinaryPi (FullData.A.row (134004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19037) := ⟨Elkies28.K28R010.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134004 : Fin 149155) 19037
    Elkies28.K28R010.datum145.translatedRoot Elkies28.K28R010.datum146.translatedRoot Elkies28.K28R010.datum147.translatedRoot
    Elkies28.K28R010.datum145.exponent Elkies28.K28R010.datum146.exponent Elkies28.K28R010.datum147.exponent
    Elkies28.K28R010.datum145.root Elkies28.K28R010.datum146.root Elkies28.K28R010.datum147.root
    2160 2161 2162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum145 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum145 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum146 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum146 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum147 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum147 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134004) =
      [(2160, 2), (2161, 2), (2162, 2)])

/-- Fully split scalar CSR row 134005, above 19081. -/
theorem row_134005 : ordinaryPi (FullData.A.row (134005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19081) := ⟨Elkies28.K28R010.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134005 : Fin 149155) 19081
    Elkies28.K28R010.datum150.translatedRoot Elkies28.K28R010.datum151.translatedRoot Elkies28.K28R010.datum152.translatedRoot
    Elkies28.K28R010.datum150.exponent Elkies28.K28R010.datum151.exponent Elkies28.K28R010.datum152.exponent
    Elkies28.K28R010.datum150.root Elkies28.K28R010.datum151.root Elkies28.K28R010.datum152.root
    2165 2166 2167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum150 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum150 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum151 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum151 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum152 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum152 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134005) =
      [(2165, 2), (2166, 2), (2167, 2)])

/-- Fully split scalar CSR row 134006, above 19181. -/
theorem row_134006 : ordinaryPi (FullData.A.row (134006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19181) := ⟨Elkies28.K28R010.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134006 : Fin 149155) 19181
    Elkies28.K28R010.datum158.translatedRoot Elkies28.K28R010.datum159.translatedRoot Elkies28.K28R010.datum160.translatedRoot
    Elkies28.K28R010.datum158.exponent Elkies28.K28R010.datum159.exponent Elkies28.K28R010.datum160.exponent
    Elkies28.K28R010.datum158.root Elkies28.K28R010.datum159.root Elkies28.K28R010.datum160.root
    2173 2174 2175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum158 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum158 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum159 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum159 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum160 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum160 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134006) =
      [(2173, 2), (2174, 2), (2175, 2)])

/-- Fully split scalar CSR row 134007, above 19259. -/
theorem row_134007 : ordinaryPi (FullData.A.row (134007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19259) := ⟨Elkies28.K28R010.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134007 : Fin 149155) 19259
    Elkies28.K28R010.datum167.translatedRoot Elkies28.K28R010.datum168.translatedRoot Elkies28.K28R010.datum169.translatedRoot
    Elkies28.K28R010.datum167.exponent Elkies28.K28R010.datum168.exponent Elkies28.K28R010.datum169.exponent
    Elkies28.K28R010.datum167.root Elkies28.K28R010.datum168.root Elkies28.K28R010.datum169.root
    2182 2183 2184
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum167 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum167 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum168 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum168 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum169 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum169 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2184, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134007) =
      [(2182, 2), (2183, 2), (2184, 2)])

/-- Fully split scalar CSR row 134008, above 19289. -/
theorem row_134008 : ordinaryPi (FullData.A.row (134008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19289) := ⟨Elkies28.K28R010.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134008 : Fin 149155) 19289
    Elkies28.K28R010.datum172.translatedRoot Elkies28.K28R010.datum173.translatedRoot Elkies28.K28R010.datum174.translatedRoot
    Elkies28.K28R010.datum172.exponent Elkies28.K28R010.datum173.exponent Elkies28.K28R010.datum174.exponent
    Elkies28.K28R010.datum172.root Elkies28.K28R010.datum173.root Elkies28.K28R010.datum174.root
    2187 2188 2189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum172 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum172 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum173 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum173 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum174 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum174 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134008) =
      [(2187, 2), (2188, 2), (2189, 2)])

/-- Fully split scalar CSR row 134009, above 19403. -/
theorem row_134009 : ordinaryPi (FullData.A.row (134009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19403) := ⟨Elkies28.K28R010.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134009 : Fin 149155) 19403
    Elkies28.K28R010.datum181.translatedRoot Elkies28.K28R010.datum182.translatedRoot Elkies28.K28R010.datum183.translatedRoot
    Elkies28.K28R010.datum181.exponent Elkies28.K28R010.datum182.exponent Elkies28.K28R010.datum183.exponent
    Elkies28.K28R010.datum181.root Elkies28.K28R010.datum182.root Elkies28.K28R010.datum183.root
    2196 2197 2198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum181 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum181 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum182 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum182 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum183 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum183 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134009) =
      [(2196, 2), (2197, 2), (2198, 2)])

/-- Fully split scalar CSR row 134010, above 19421. -/
theorem row_134010 : ordinaryPi (FullData.A.row (134010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19421) := ⟨Elkies28.K28R010.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134010 : Fin 149155) 19421
    Elkies28.K28R010.datum184.translatedRoot Elkies28.K28R010.datum185.translatedRoot Elkies28.K28R010.datum186.translatedRoot
    Elkies28.K28R010.datum184.exponent Elkies28.K28R010.datum185.exponent Elkies28.K28R010.datum186.exponent
    Elkies28.K28R010.datum184.root Elkies28.K28R010.datum185.root Elkies28.K28R010.datum186.root
    2199 2200 2201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum184 ∈ Elkies28.K28C010.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum184 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum185 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum185 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum186 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum186 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134010) =
      [(2199, 2), (2200, 2), (2201, 2)])

/-- Fully split scalar CSR row 134011, above 19441. -/
theorem row_134011 : ordinaryPi (FullData.A.row (134011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19441) := ⟨Elkies28.K28R010.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134011 : Fin 149155) 19441
    Elkies28.K28R010.datum191.translatedRoot Elkies28.K28R010.datum192.translatedRoot Elkies28.K28R010.datum193.translatedRoot
    Elkies28.K28R010.datum191.exponent Elkies28.K28R010.datum192.exponent Elkies28.K28R010.datum193.exponent
    Elkies28.K28R010.datum191.root Elkies28.K28R010.datum192.root Elkies28.K28R010.datum193.root
    2206 2207 2208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum191 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum191 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum192 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum192 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum193 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum193 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134011) =
      [(2206, 2), (2207, 2), (2208, 2)])

/-- Fully split scalar CSR row 134012, above 19477. -/
theorem row_134012 : ordinaryPi (FullData.A.row (134012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19477) := ⟨Elkies28.K28R010.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134012 : Fin 149155) 19477
    Elkies28.K28R010.datum195.translatedRoot Elkies28.K28R010.datum196.translatedRoot Elkies28.K28R010.datum197.translatedRoot
    Elkies28.K28R010.datum195.exponent Elkies28.K28R010.datum196.exponent Elkies28.K28R010.datum197.exponent
    Elkies28.K28R010.datum195.root Elkies28.K28R010.datum196.root Elkies28.K28R010.datum197.root
    2210 2211 2212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum195 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum195 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum196 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum196 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum197 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum197 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134012) =
      [(2210, 2), (2211, 2), (2212, 2)])

/-- Fully split scalar CSR row 134013, above 19483. -/
theorem row_134013 : ordinaryPi (FullData.A.row (134013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19483) := ⟨Elkies28.K28R010.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134013 : Fin 149155) 19483
    Elkies28.K28R010.datum198.translatedRoot Elkies28.K28R010.datum199.translatedRoot Elkies28.K28R011.datum000.translatedRoot
    Elkies28.K28R010.datum198.exponent Elkies28.K28R010.datum199.exponent Elkies28.K28R011.datum000.exponent
    Elkies28.K28R010.datum198.root Elkies28.K28R010.datum199.root Elkies28.K28R011.datum000.root
    2213 2214 2215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum198 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum198 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum199 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum199 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum000 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum000 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134013) =
      [(2213, 2), (2214, 2), (2215, 2)])

/-- Fully split scalar CSR row 134014, above 19507. -/
theorem row_134014 : ordinaryPi (FullData.A.row (134014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19507) := ⟨Elkies28.K28R011.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134014 : Fin 149155) 19507
    Elkies28.K28R011.datum003.translatedRoot Elkies28.K28R011.datum004.translatedRoot Elkies28.K28R011.datum005.translatedRoot
    Elkies28.K28R011.datum003.exponent Elkies28.K28R011.datum004.exponent Elkies28.K28R011.datum005.exponent
    Elkies28.K28R011.datum003.root Elkies28.K28R011.datum004.root Elkies28.K28R011.datum005.root
    2218 2219 2220
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum003 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum003 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum004 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum004 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum005 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum005 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2220, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134014) =
      [(2218, 2), (2219, 2), (2220, 2)])

/-- Fully split scalar CSR row 134015, above 19531. -/
theorem row_134015 : ordinaryPi (FullData.A.row (134015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19531) := ⟨Elkies28.K28R011.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134015 : Fin 149155) 19531
    Elkies28.K28R011.datum006.translatedRoot Elkies28.K28R011.datum007.translatedRoot Elkies28.K28R011.datum008.translatedRoot
    Elkies28.K28R011.datum006.exponent Elkies28.K28R011.datum007.exponent Elkies28.K28R011.datum008.exponent
    Elkies28.K28R011.datum006.root Elkies28.K28R011.datum007.root Elkies28.K28R011.datum008.root
    2221 2222 2223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum006 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum006 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum007 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum007 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum008 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum008 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134015) =
      [(2221, 2), (2222, 2), (2223, 2)])

/-- Fully split scalar CSR row 134016, above 19577. -/
theorem row_134016 : ordinaryPi (FullData.A.row (134016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19577) := ⟨Elkies28.K28R011.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134016 : Fin 149155) 19577
    Elkies28.K28R011.datum013.translatedRoot Elkies28.K28R011.datum014.translatedRoot Elkies28.K28R011.datum015.translatedRoot
    Elkies28.K28R011.datum013.exponent Elkies28.K28R011.datum014.exponent Elkies28.K28R011.datum015.exponent
    Elkies28.K28R011.datum013.root Elkies28.K28R011.datum014.root Elkies28.K28R011.datum015.root
    2228 2229 2230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum013 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum013 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum014 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum014 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum015 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum015 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134016) =
      [(2228, 2), (2229, 2), (2230, 2)])

/-- Fully split scalar CSR row 134017, above 19597. -/
theorem row_134017 : ordinaryPi (FullData.A.row (134017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19597) := ⟨Elkies28.K28R011.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134017 : Fin 149155) 19597
    Elkies28.K28R011.datum017.translatedRoot Elkies28.K28R011.datum018.translatedRoot Elkies28.K28R011.datum019.translatedRoot
    Elkies28.K28R011.datum017.exponent Elkies28.K28R011.datum018.exponent Elkies28.K28R011.datum019.exponent
    Elkies28.K28R011.datum017.root Elkies28.K28R011.datum018.root Elkies28.K28R011.datum019.root
    2232 2233 2234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum017 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum017 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum018 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum018 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum019 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum019 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134017) =
      [(2232, 2), (2233, 2), (2234, 2)])

/-- Fully split scalar CSR row 134018, above 19661. -/
theorem row_134018 : ordinaryPi (FullData.A.row (134018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19661) := ⟨Elkies28.K28R011.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134018 : Fin 149155) 19661
    Elkies28.K28R011.datum021.translatedRoot Elkies28.K28R011.datum022.translatedRoot Elkies28.K28R011.datum023.translatedRoot
    Elkies28.K28R011.datum021.exponent Elkies28.K28R011.datum022.exponent Elkies28.K28R011.datum023.exponent
    Elkies28.K28R011.datum021.root Elkies28.K28R011.datum022.root Elkies28.K28R011.datum023.root
    2236 2237 2238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum021 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum021 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum022 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum022 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum023 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum023 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134018) =
      [(2236, 2), (2237, 2), (2238, 2)])

/-- Fully split scalar CSR row 134019, above 19717. -/
theorem row_134019 : ordinaryPi (FullData.A.row (134019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19717) := ⟨Elkies28.K28R011.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134019 : Fin 149155) 19717
    Elkies28.K28R011.datum025.translatedRoot Elkies28.K28R011.datum026.translatedRoot Elkies28.K28R011.datum027.translatedRoot
    Elkies28.K28R011.datum025.exponent Elkies28.K28R011.datum026.exponent Elkies28.K28R011.datum027.exponent
    Elkies28.K28R011.datum025.root Elkies28.K28R011.datum026.root Elkies28.K28R011.datum027.root
    2240 2241 2242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum025 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum025 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum026 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum026 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum027 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum027 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134019) =
      [(2240, 2), (2241, 2), (2242, 2)])

/-- Fully split scalar CSR row 134020, above 19727. -/
theorem row_134020 : ordinaryPi (FullData.A.row (134020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19727) := ⟨Elkies28.K28R011.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134020 : Fin 149155) 19727
    Elkies28.K28R011.datum028.translatedRoot Elkies28.K28R011.datum029.translatedRoot Elkies28.K28R011.datum030.translatedRoot
    Elkies28.K28R011.datum028.exponent Elkies28.K28R011.datum029.exponent Elkies28.K28R011.datum030.exponent
    Elkies28.K28R011.datum028.root Elkies28.K28R011.datum029.root Elkies28.K28R011.datum030.root
    2243 2244 2245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum028 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum028 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum029 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum029 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum030 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum030 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134020) =
      [(2243, 2), (2244, 2), (2245, 2)])

/-- Fully split scalar CSR row 134021, above 19777. -/
theorem row_134021 : ordinaryPi (FullData.A.row (134021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19777) := ⟨Elkies28.K28R011.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134021 : Fin 149155) 19777
    Elkies28.K28R011.datum036.translatedRoot Elkies28.K28R011.datum037.translatedRoot Elkies28.K28R011.datum038.translatedRoot
    Elkies28.K28R011.datum036.exponent Elkies28.K28R011.datum037.exponent Elkies28.K28R011.datum038.exponent
    Elkies28.K28R011.datum036.root Elkies28.K28R011.datum037.root Elkies28.K28R011.datum038.root
    2251 2252 2253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum036 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum036 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum037 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum037 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum038 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum038 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134021) =
      [(2251, 2), (2252, 2), (2253, 2)])

/-- Fully split scalar CSR row 134022, above 19891. -/
theorem row_134022 : ordinaryPi (FullData.A.row (134022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19891) := ⟨Elkies28.K28R011.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134022 : Fin 149155) 19891
    Elkies28.K28R011.datum045.translatedRoot Elkies28.K28R011.datum046.translatedRoot Elkies28.K28R011.datum047.translatedRoot
    Elkies28.K28R011.datum045.exponent Elkies28.K28R011.datum046.exponent Elkies28.K28R011.datum047.exponent
    Elkies28.K28R011.datum045.root Elkies28.K28R011.datum046.root Elkies28.K28R011.datum047.root
    2260 2261 2262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum045 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum045 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum046 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum046 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum047 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum047 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134022) =
      [(2260, 2), (2261, 2), (2262, 2)])

/-- Fully split scalar CSR row 134023, above 19961. -/
theorem row_134023 : ordinaryPi (FullData.A.row (134023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 19961) := ⟨Elkies28.K28R011.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134023 : Fin 149155) 19961
    Elkies28.K28R011.datum053.translatedRoot Elkies28.K28R011.datum054.translatedRoot Elkies28.K28R011.datum055.translatedRoot
    Elkies28.K28R011.datum053.exponent Elkies28.K28R011.datum054.exponent Elkies28.K28R011.datum055.exponent
    Elkies28.K28R011.datum053.root Elkies28.K28R011.datum054.root Elkies28.K28R011.datum055.root
    2268 2269 2270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum053 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum053 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum054 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum054 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum055 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum055 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134023) =
      [(2268, 2), (2269, 2), (2270, 2)])

/-- Fully split scalar CSR row 134024, above 20071. -/
theorem row_134024 : ordinaryPi (FullData.A.row (134024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 20071) := ⟨Elkies28.K28R011.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134024 : Fin 149155) 20071
    Elkies28.K28R011.datum066.translatedRoot Elkies28.K28R011.datum067.translatedRoot Elkies28.K28R011.datum068.translatedRoot
    Elkies28.K28R011.datum066.exponent Elkies28.K28R011.datum067.exponent Elkies28.K28R011.datum068.exponent
    Elkies28.K28R011.datum066.root Elkies28.K28R011.datum067.root Elkies28.K28R011.datum068.root
    2281 2282 2283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum066 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum066 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum067 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum067 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum068 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum068 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134024) =
      [(2281, 2), (2282, 2), (2283, 2)])

/-- Fully split scalar CSR row 134025, above 20101. -/
theorem row_134025 : ordinaryPi (FullData.A.row (134025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 20101) := ⟨Elkies28.K28R011.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134025 : Fin 149155) 20101
    Elkies28.K28R011.datum070.translatedRoot Elkies28.K28R011.datum071.translatedRoot Elkies28.K28R011.datum072.translatedRoot
    Elkies28.K28R011.datum070.exponent Elkies28.K28R011.datum071.exponent Elkies28.K28R011.datum072.exponent
    Elkies28.K28R011.datum070.root Elkies28.K28R011.datum071.root Elkies28.K28R011.datum072.root
    2285 2286 2287
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum070 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum070 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum071 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum071 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum072 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum072 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2287, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134025) =
      [(2285, 2), (2286, 2), (2287, 2)])

/-- Fully split scalar CSR row 134026, above 20113. -/
theorem row_134026 : ordinaryPi (FullData.A.row (134026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 20113) := ⟨Elkies28.K28R011.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134026 : Fin 149155) 20113
    Elkies28.K28R011.datum074.translatedRoot Elkies28.K28R011.datum075.translatedRoot Elkies28.K28R011.datum076.translatedRoot
    Elkies28.K28R011.datum074.exponent Elkies28.K28R011.datum075.exponent Elkies28.K28R011.datum076.exponent
    Elkies28.K28R011.datum074.root Elkies28.K28R011.datum075.root Elkies28.K28R011.datum076.root
    2289 2290 2291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum074 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum074 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum075 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum075 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum076 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum076 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134026) =
      [(2289, 2), (2290, 2), (2291, 2)])

/-- Fully split scalar CSR row 134027, above 20117. -/
theorem row_134027 : ordinaryPi (FullData.A.row (134027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 20117) := ⟨Elkies28.K28R011.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134027 : Fin 149155) 20117
    Elkies28.K28R011.datum077.translatedRoot Elkies28.K28R011.datum078.translatedRoot Elkies28.K28R011.datum079.translatedRoot
    Elkies28.K28R011.datum077.exponent Elkies28.K28R011.datum078.exponent Elkies28.K28R011.datum079.exponent
    Elkies28.K28R011.datum077.root Elkies28.K28R011.datum078.root Elkies28.K28R011.datum079.root
    2292 2293 2294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum077 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum077 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum078 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum078 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum079 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum079 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134027) =
      [(2292, 2), (2293, 2), (2294, 2)])

/-- Fully split scalar CSR row 134028, above 20123. -/
theorem row_134028 : ordinaryPi (FullData.A.row (134028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 20123) := ⟨Elkies28.K28R011.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134028 : Fin 149155) 20123
    Elkies28.K28R011.datum080.translatedRoot Elkies28.K28R011.datum081.translatedRoot Elkies28.K28R011.datum082.translatedRoot
    Elkies28.K28R011.datum080.exponent Elkies28.K28R011.datum081.exponent Elkies28.K28R011.datum082.exponent
    Elkies28.K28R011.datum080.root Elkies28.K28R011.datum081.root Elkies28.K28R011.datum082.root
    2295 2296 2297
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum080 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum080 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum081 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum081 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum082 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum082 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2297, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134028) =
      [(2295, 2), (2296, 2), (2297, 2)])

/-- Fully split scalar CSR row 134029, above 20231. -/
theorem row_134029 : ordinaryPi (FullData.A.row (134029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 20231) := ⟨Elkies28.K28R011.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134029 : Fin 149155) 20231
    Elkies28.K28R011.datum091.translatedRoot Elkies28.K28R011.datum092.translatedRoot Elkies28.K28R011.datum093.translatedRoot
    Elkies28.K28R011.datum091.exponent Elkies28.K28R011.datum092.exponent Elkies28.K28R011.datum093.exponent
    Elkies28.K28R011.datum091.root Elkies28.K28R011.datum092.root Elkies28.K28R011.datum093.root
    2306 2307 2308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum091 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum091 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum092 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum092 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum093 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum093 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134029) =
      [(2306, 2), (2307, 2), (2308, 2)])

/-- Fully split scalar CSR row 134030, above 20261. -/
theorem row_134030 : ordinaryPi (FullData.A.row (134030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 20261) := ⟨Elkies28.K28R011.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134030 : Fin 149155) 20261
    Elkies28.K28R011.datum095.translatedRoot Elkies28.K28R011.datum096.translatedRoot Elkies28.K28R011.datum097.translatedRoot
    Elkies28.K28R011.datum095.exponent Elkies28.K28R011.datum096.exponent Elkies28.K28R011.datum097.exponent
    Elkies28.K28R011.datum095.root Elkies28.K28R011.datum096.root Elkies28.K28R011.datum097.root
    2310 2311 2312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum095 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum095 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum096 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum096 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum097 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum097 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134030) =
      [(2310, 2), (2311, 2), (2312, 2)])

/-- Fully split scalar CSR row 134031, above 20323. -/
theorem row_134031 : ordinaryPi (FullData.A.row (134031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 20323) := ⟨Elkies28.K28R011.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134031 : Fin 149155) 20323
    Elkies28.K28R011.datum100.translatedRoot Elkies28.K28R011.datum101.translatedRoot Elkies28.K28R011.datum102.translatedRoot
    Elkies28.K28R011.datum100.exponent Elkies28.K28R011.datum101.exponent Elkies28.K28R011.datum102.exponent
    Elkies28.K28R011.datum100.root Elkies28.K28R011.datum101.root Elkies28.K28R011.datum102.root
    2315 2316 2317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum100 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum100 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum101 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum101 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum102 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum102 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134031) =
      [(2315, 2), (2316, 2), (2317, 2)])

/-- Fully split scalar CSR row 134032, above 20639. -/
theorem row_134032 : ordinaryPi (FullData.A.row (134032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 20639) := ⟨Elkies28.K28R011.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134032 : Fin 149155) 20639
    Elkies28.K28R011.datum122.translatedRoot Elkies28.K28R011.datum123.translatedRoot Elkies28.K28R011.datum124.translatedRoot
    Elkies28.K28R011.datum122.exponent Elkies28.K28R011.datum123.exponent Elkies28.K28R011.datum124.exponent
    Elkies28.K28R011.datum122.root Elkies28.K28R011.datum123.root Elkies28.K28R011.datum124.root
    2337 2338 2339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum122 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum122 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum123 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum123 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum124 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum124 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134032) =
      [(2337, 2), (2338, 2), (2339, 2)])

/-- Fully split scalar CSR row 134033, above 20681. -/
theorem row_134033 : ordinaryPi (FullData.A.row (134033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 20681) := ⟨Elkies28.K28R011.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134033 : Fin 149155) 20681
    Elkies28.K28R011.datum125.translatedRoot Elkies28.K28R011.datum126.translatedRoot Elkies28.K28R011.datum127.translatedRoot
    Elkies28.K28R011.datum125.exponent Elkies28.K28R011.datum126.exponent Elkies28.K28R011.datum127.exponent
    Elkies28.K28R011.datum125.root Elkies28.K28R011.datum126.root Elkies28.K28R011.datum127.root
    2340 2341 2342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum125 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum125 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum126 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum126 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum127 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum127 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134033) =
      [(2340, 2), (2341, 2), (2342, 2)])

/-- Fully split scalar CSR row 134034, above 20897. -/
theorem row_134034 : ordinaryPi (FullData.A.row (134034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 20897) := ⟨Elkies28.K28R011.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134034 : Fin 149155) 20897
    Elkies28.K28R011.datum139.translatedRoot Elkies28.K28R011.datum140.translatedRoot Elkies28.K28R011.datum141.translatedRoot
    Elkies28.K28R011.datum139.exponent Elkies28.K28R011.datum140.exponent Elkies28.K28R011.datum141.exponent
    Elkies28.K28R011.datum139.root Elkies28.K28R011.datum140.root Elkies28.K28R011.datum141.root
    2354 2355 2356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum139 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum139 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum140 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum140 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum141 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum141 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134034) =
      [(2354, 2), (2355, 2), (2356, 2)])

/-- Fully split scalar CSR row 134035, above 20939. -/
theorem row_134035 : ordinaryPi (FullData.A.row (134035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 20939) := ⟨Elkies28.K28R011.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134035 : Fin 149155) 20939
    Elkies28.K28R011.datum144.translatedRoot Elkies28.K28R011.datum145.translatedRoot Elkies28.K28R011.datum146.translatedRoot
    Elkies28.K28R011.datum144.exponent Elkies28.K28R011.datum145.exponent Elkies28.K28R011.datum146.exponent
    Elkies28.K28R011.datum144.root Elkies28.K28R011.datum145.root Elkies28.K28R011.datum146.root
    2359 2360 2361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum144 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum144 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum145 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum145 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum146 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum146 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134035) =
      [(2359, 2), (2360, 2), (2361, 2)])

/-- Fully split scalar CSR row 134036, above 21013. -/
theorem row_134036 : ordinaryPi (FullData.A.row (134036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 21013) := ⟨Elkies28.K28R011.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134036 : Fin 149155) 21013
    Elkies28.K28R011.datum152.translatedRoot Elkies28.K28R011.datum153.translatedRoot Elkies28.K28R011.datum154.translatedRoot
    Elkies28.K28R011.datum152.exponent Elkies28.K28R011.datum153.exponent Elkies28.K28R011.datum154.exponent
    Elkies28.K28R011.datum152.root Elkies28.K28R011.datum153.root Elkies28.K28R011.datum154.root
    2367 2368 2369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum152 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum152 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum153 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum153 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum154 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum154 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134036) =
      [(2367, 2), (2368, 2), (2369, 2)])

/-- Fully split scalar CSR row 134037, above 21023. -/
theorem row_134037 : ordinaryPi (FullData.A.row (134037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 21023) := ⟨Elkies28.K28R011.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134037 : Fin 149155) 21023
    Elkies28.K28R011.datum157.translatedRoot Elkies28.K28R011.datum158.translatedRoot Elkies28.K28R011.datum159.translatedRoot
    Elkies28.K28R011.datum157.exponent Elkies28.K28R011.datum158.exponent Elkies28.K28R011.datum159.exponent
    Elkies28.K28R011.datum157.root Elkies28.K28R011.datum158.root Elkies28.K28R011.datum159.root
    2372 2373 2374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum157 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum157 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum158 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum158 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum159 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum159 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134037) =
      [(2372, 2), (2373, 2), (2374, 2)])

/-- Fully split scalar CSR row 134038, above 21067. -/
theorem row_134038 : ordinaryPi (FullData.A.row (134038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 21067) := ⟨Elkies28.K28R011.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134038 : Fin 149155) 21067
    Elkies28.K28R011.datum160.translatedRoot Elkies28.K28R011.datum161.translatedRoot Elkies28.K28R011.datum162.translatedRoot
    Elkies28.K28R011.datum160.exponent Elkies28.K28R011.datum161.exponent Elkies28.K28R011.datum162.exponent
    Elkies28.K28R011.datum160.root Elkies28.K28R011.datum161.root Elkies28.K28R011.datum162.root
    2375 2376 2377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum160 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum160 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum161 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum161 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum162 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum162 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134038) =
      [(2375, 2), (2376, 2), (2377, 2)])

/-- Fully split scalar CSR row 134039, above 21157. -/
theorem row_134039 : ordinaryPi (FullData.A.row (134039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 21157) := ⟨Elkies28.K28R011.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134039 : Fin 149155) 21157
    Elkies28.K28R011.datum166.translatedRoot Elkies28.K28R011.datum167.translatedRoot Elkies28.K28R011.datum168.translatedRoot
    Elkies28.K28R011.datum166.exponent Elkies28.K28R011.datum167.exponent Elkies28.K28R011.datum168.exponent
    Elkies28.K28R011.datum166.root Elkies28.K28R011.datum167.root Elkies28.K28R011.datum168.root
    2381 2382 2383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum166 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum166 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum167 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum167 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum168 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum168 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134039) =
      [(2381, 2), (2382, 2), (2383, 2)])

/-- Fully split scalar CSR row 134040, above 21211. -/
theorem row_134040 : ordinaryPi (FullData.A.row (134040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 21211) := ⟨Elkies28.K28R011.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134040 : Fin 149155) 21211
    Elkies28.K28R011.datum172.translatedRoot Elkies28.K28R011.datum173.translatedRoot Elkies28.K28R011.datum174.translatedRoot
    Elkies28.K28R011.datum172.exponent Elkies28.K28R011.datum173.exponent Elkies28.K28R011.datum174.exponent
    Elkies28.K28R011.datum172.root Elkies28.K28R011.datum173.root Elkies28.K28R011.datum174.root
    2387 2388 2389
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum172 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum172 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum173 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum173 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum174 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum174 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2389, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134040) =
      [(2387, 2), (2388, 2), (2389, 2)])

/-- Fully split scalar CSR row 134041, above 21319. -/
theorem row_134041 : ordinaryPi (FullData.A.row (134041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 21319) := ⟨Elkies28.K28R011.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134041 : Fin 149155) 21319
    Elkies28.K28R011.datum177.translatedRoot Elkies28.K28R011.datum178.translatedRoot Elkies28.K28R011.datum179.translatedRoot
    Elkies28.K28R011.datum177.exponent Elkies28.K28R011.datum178.exponent Elkies28.K28R011.datum179.exponent
    Elkies28.K28R011.datum177.root Elkies28.K28R011.datum178.root Elkies28.K28R011.datum179.root
    2392 2393 2394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum177 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum177 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum178 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum178 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum179 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum179 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134041) =
      [(2392, 2), (2393, 2), (2394, 2)])

/-- Fully split scalar CSR row 134042, above 21391. -/
theorem row_134042 : ordinaryPi (FullData.A.row (134042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 21391) := ⟨Elkies28.K28R011.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134042 : Fin 149155) 21391
    Elkies28.K28R011.datum182.translatedRoot Elkies28.K28R011.datum183.translatedRoot Elkies28.K28R011.datum184.translatedRoot
    Elkies28.K28R011.datum182.exponent Elkies28.K28R011.datum183.exponent Elkies28.K28R011.datum184.exponent
    Elkies28.K28R011.datum182.root Elkies28.K28R011.datum183.root Elkies28.K28R011.datum184.root
    2397 2398 2399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum182 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum182 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum183 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum183 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum184 ∈ Elkies28.K28C011.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum184 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134042) =
      [(2397, 2), (2398, 2), (2399, 2)])

/-- Fully split scalar CSR row 134043, above 21397. -/
theorem row_134043 : ordinaryPi (FullData.A.row (134043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 21397) := ⟨Elkies28.K28R011.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134043 : Fin 149155) 21397
    Elkies28.K28R011.datum185.translatedRoot Elkies28.K28R011.datum186.translatedRoot Elkies28.K28R011.datum187.translatedRoot
    Elkies28.K28R011.datum185.exponent Elkies28.K28R011.datum186.exponent Elkies28.K28R011.datum187.exponent
    Elkies28.K28R011.datum185.root Elkies28.K28R011.datum186.root Elkies28.K28R011.datum187.root
    2400 2401 2402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum185 ∈ Elkies28.K28C012.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum185 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum186 ∈ Elkies28.K28C012.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum186 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum187 ∈ Elkies28.K28C012.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum187 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134043) =
      [(2400, 2), (2401, 2), (2402, 2)])

/-- Fully split scalar CSR row 134044, above 21499. -/
theorem row_134044 : ordinaryPi (FullData.A.row (134044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 21499) := ⟨Elkies28.K28R011.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134044 : Fin 149155) 21499
    Elkies28.K28R011.datum193.translatedRoot Elkies28.K28R011.datum194.translatedRoot Elkies28.K28R011.datum195.translatedRoot
    Elkies28.K28R011.datum193.exponent Elkies28.K28R011.datum194.exponent Elkies28.K28R011.datum195.exponent
    Elkies28.K28R011.datum193.root Elkies28.K28R011.datum194.root Elkies28.K28R011.datum195.root
    2408 2409 2410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum193 ∈ Elkies28.K28C012.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum193 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum194 ∈ Elkies28.K28C012.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum194 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum195 ∈ Elkies28.K28C012.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum195 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R011.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨2410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134044) =
      [(2408, 2), (2409, 2), (2410, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
