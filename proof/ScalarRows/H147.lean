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
/-- Fully split scalar CSR row 148346, above 1133359. -/
theorem row_148346 : ordinaryPi (FullData.A.row (148346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1133359) := ⟨Elkies28.K28Z040.datum613.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148346 : Fin 149155) 1133359
    Elkies28.K28Z040.datum613.translatedRoot Elkies28.K28Z040.datum614.translatedRoot Elkies28.K28Z040.datum615.translatedRoot
    Elkies28.K28Z040.datum613.exponent Elkies28.K28Z040.datum614.exponent Elkies28.K28Z040.datum615.exponent
    Elkies28.K28Z040.datum613.root Elkies28.K28Z040.datum614.root Elkies28.K28Z040.datum615.root
    88030 88031 88032
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum613 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum613 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum613 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum613 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum613 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum614 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum614 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum614 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum615 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum615 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum615 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88032, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148346) =
      [(88030, 2), (88031, 2), (88032, 2)])

/-- Fully split scalar CSR row 148347, above 1133477. -/
theorem row_148347 : ordinaryPi (FullData.A.row (148347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1133477) := ⟨Elkies28.K28Z040.datum620.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148347 : Fin 149155) 1133477
    Elkies28.K28Z040.datum620.translatedRoot Elkies28.K28Z040.datum621.translatedRoot Elkies28.K28Z040.datum622.translatedRoot
    Elkies28.K28Z040.datum620.exponent Elkies28.K28Z040.datum621.exponent Elkies28.K28Z040.datum622.exponent
    Elkies28.K28Z040.datum620.root Elkies28.K28Z040.datum621.root Elkies28.K28Z040.datum622.root
    88037 88038 88039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum620 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum620 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum620 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum621 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum621 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum621 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum622 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum622 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum622 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148347) =
      [(88037, 2), (88038, 2), (88039, 2)])

/-- Fully split scalar CSR row 148348, above 1133651. -/
theorem row_148348 : ordinaryPi (FullData.A.row (148348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1133651) := ⟨Elkies28.K28Z040.datum630.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148348 : Fin 149155) 1133651
    Elkies28.K28Z040.datum630.translatedRoot Elkies28.K28Z040.datum631.translatedRoot Elkies28.K28Z040.datum632.translatedRoot
    Elkies28.K28Z040.datum630.exponent Elkies28.K28Z040.datum631.exponent Elkies28.K28Z040.datum632.exponent
    Elkies28.K28Z040.datum630.root Elkies28.K28Z040.datum631.root Elkies28.K28Z040.datum632.root
    88047 88048 88049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum630 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum630 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum630 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum631 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum631 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum631 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum632 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum632 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum632 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148348) =
      [(88047, 2), (88048, 2), (88049, 2)])

/-- Fully split scalar CSR row 148349, above 1133677. -/
theorem row_148349 : ordinaryPi (FullData.A.row (148349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1133677) := ⟨Elkies28.K28Z040.datum634.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148349 : Fin 149155) 1133677
    Elkies28.K28Z040.datum634.translatedRoot Elkies28.K28Z040.datum635.translatedRoot Elkies28.K28Z040.datum636.translatedRoot
    Elkies28.K28Z040.datum634.exponent Elkies28.K28Z040.datum635.exponent Elkies28.K28Z040.datum636.exponent
    Elkies28.K28Z040.datum634.root Elkies28.K28Z040.datum635.root Elkies28.K28Z040.datum636.root
    88051 88052 88053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum634 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum634 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum634 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum635 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum635 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum635 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum636 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum636 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum636 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148349) =
      [(88051, 2), (88052, 2), (88053, 2)])

/-- Fully split scalar CSR row 148350, above 1133681. -/
theorem row_148350 : ordinaryPi (FullData.A.row (148350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1133681) := ⟨Elkies28.K28Z040.datum637.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148350 : Fin 149155) 1133681
    Elkies28.K28Z040.datum637.translatedRoot Elkies28.K28Z040.datum638.translatedRoot Elkies28.K28Z040.datum639.translatedRoot
    Elkies28.K28Z040.datum637.exponent Elkies28.K28Z040.datum638.exponent Elkies28.K28Z040.datum639.exponent
    Elkies28.K28Z040.datum637.root Elkies28.K28Z040.datum638.root Elkies28.K28Z040.datum639.root
    88054 88055 88056
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum637 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum637 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum637 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum638 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum638 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum638 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum639 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum639 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum639 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88056, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148350) =
      [(88054, 2), (88055, 2), (88056, 2)])

/-- Fully split scalar CSR row 148351, above 1133731. -/
theorem row_148351 : ordinaryPi (FullData.A.row (148351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1133731) := ⟨Elkies28.K28Z040.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148351 : Fin 149155) 1133731
    Elkies28.K28Z040.datum642.translatedRoot Elkies28.K28Z040.datum643.translatedRoot Elkies28.K28Z040.datum644.translatedRoot
    Elkies28.K28Z040.datum642.exponent Elkies28.K28Z040.datum643.exponent Elkies28.K28Z040.datum644.exponent
    Elkies28.K28Z040.datum642.root Elkies28.K28Z040.datum643.root Elkies28.K28Z040.datum644.root
    88059 88060 88061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum642 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum642 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum642 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum643 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum643 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum643 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum644 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum644 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum644 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148351) =
      [(88059, 2), (88060, 2), (88061, 2)])

/-- Fully split scalar CSR row 148352, above 1133809. -/
theorem row_148352 : ordinaryPi (FullData.A.row (148352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1133809) := ⟨Elkies28.K28Z040.datum646.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148352 : Fin 149155) 1133809
    Elkies28.K28Z040.datum646.translatedRoot Elkies28.K28Z040.datum647.translatedRoot Elkies28.K28Z040.datum648.translatedRoot
    Elkies28.K28Z040.datum646.exponent Elkies28.K28Z040.datum647.exponent Elkies28.K28Z040.datum648.exponent
    Elkies28.K28Z040.datum646.root Elkies28.K28Z040.datum647.root Elkies28.K28Z040.datum648.root
    88063 88064 88065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum646 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum646 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum646 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum647 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum647 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum647 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum648 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum648 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum648 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148352) =
      [(88063, 2), (88064, 2), (88065, 2)])

/-- Fully split scalar CSR row 148353, above 1133903. -/
theorem row_148353 : ordinaryPi (FullData.A.row (148353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1133903) := ⟨Elkies28.K28Z040.datum655.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148353 : Fin 149155) 1133903
    Elkies28.K28Z040.datum655.translatedRoot Elkies28.K28Z040.datum656.translatedRoot Elkies28.K28Z040.datum657.translatedRoot
    Elkies28.K28Z040.datum655.exponent Elkies28.K28Z040.datum656.exponent Elkies28.K28Z040.datum657.exponent
    Elkies28.K28Z040.datum655.root Elkies28.K28Z040.datum656.root Elkies28.K28Z040.datum657.root
    88072 88073 88074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum655 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum655 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum655 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum656 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum656 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum656 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum657 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum657 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum657 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148353) =
      [(88072, 2), (88073, 2), (88074, 2)])

/-- Fully split scalar CSR row 148354, above 1134389. -/
theorem row_148354 : ordinaryPi (FullData.A.row (148354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1134389) := ⟨Elkies28.K28Z040.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148354 : Fin 149155) 1134389
    Elkies28.K28Z040.datum680.translatedRoot Elkies28.K28Z040.datum681.translatedRoot Elkies28.K28Z040.datum682.translatedRoot
    Elkies28.K28Z040.datum680.exponent Elkies28.K28Z040.datum681.exponent Elkies28.K28Z040.datum682.exponent
    Elkies28.K28Z040.datum680.root Elkies28.K28Z040.datum681.root Elkies28.K28Z040.datum682.root
    88097 88098 88099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum680 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum680 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum680 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum681 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum681 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum681 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum682 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum682 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum682 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148354) =
      [(88097, 2), (88098, 2), (88099, 2)])

/-- Fully split scalar CSR row 148355, above 1134449. -/
theorem row_148355 : ordinaryPi (FullData.A.row (148355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1134449) := ⟨Elkies28.K28Z040.datum686.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148355 : Fin 149155) 1134449
    Elkies28.K28Z040.datum686.translatedRoot Elkies28.K28Z040.datum687.translatedRoot Elkies28.K28Z040.datum688.translatedRoot
    Elkies28.K28Z040.datum686.exponent Elkies28.K28Z040.datum687.exponent Elkies28.K28Z040.datum688.exponent
    Elkies28.K28Z040.datum686.root Elkies28.K28Z040.datum687.root Elkies28.K28Z040.datum688.root
    88103 88104 88105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum686 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum686 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum686 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum687 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum687 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum687 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum688 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum688 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum688 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148355) =
      [(88103, 2), (88104, 2), (88105, 2)])

/-- Fully split scalar CSR row 148356, above 1134481. -/
theorem row_148356 : ordinaryPi (FullData.A.row (148356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1134481) := ⟨Elkies28.K28Z040.datum691.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148356 : Fin 149155) 1134481
    Elkies28.K28Z040.datum691.translatedRoot Elkies28.K28Z040.datum692.translatedRoot Elkies28.K28Z040.datum693.translatedRoot
    Elkies28.K28Z040.datum691.exponent Elkies28.K28Z040.datum692.exponent Elkies28.K28Z040.datum693.exponent
    Elkies28.K28Z040.datum691.root Elkies28.K28Z040.datum692.root Elkies28.K28Z040.datum693.root
    88108 88109 88110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum691 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum691 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum691 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum692 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum692 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum692 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum693 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum693 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum693 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148356) =
      [(88108, 2), (88109, 2), (88110, 2)])

/-- Fully split scalar CSR row 148357, above 1134611. -/
theorem row_148357 : ordinaryPi (FullData.A.row (148357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1134611) := ⟨Elkies28.K28Z040.datum699.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148357 : Fin 149155) 1134611
    Elkies28.K28Z040.datum699.translatedRoot Elkies28.K28Z040.datum700.translatedRoot Elkies28.K28Z040.datum701.translatedRoot
    Elkies28.K28Z040.datum699.exponent Elkies28.K28Z040.datum700.exponent Elkies28.K28Z040.datum701.exponent
    Elkies28.K28Z040.datum699.root Elkies28.K28Z040.datum700.root Elkies28.K28Z040.datum701.root
    88116 88117 88118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum699 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum699 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum699 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum700 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum700 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum700 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum701 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum701 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum701 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148357) =
      [(88116, 2), (88117, 2), (88118, 2)])

/-- Fully split scalar CSR row 148358, above 1134697. -/
theorem row_148358 : ordinaryPi (FullData.A.row (148358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1134697) := ⟨Elkies28.K28Z040.datum704.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148358 : Fin 149155) 1134697
    Elkies28.K28Z040.datum704.translatedRoot Elkies28.K28Z040.datum705.translatedRoot Elkies28.K28Z040.datum706.translatedRoot
    Elkies28.K28Z040.datum704.exponent Elkies28.K28Z040.datum705.exponent Elkies28.K28Z040.datum706.exponent
    Elkies28.K28Z040.datum704.root Elkies28.K28Z040.datum705.root Elkies28.K28Z040.datum706.root
    88121 88122 88123
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum704 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum704 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum704 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum705 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum705 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum705 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum706 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum706 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum706 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88123, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148358) =
      [(88121, 2), (88122, 2), (88123, 2)])

/-- Fully split scalar CSR row 148359, above 1134841. -/
theorem row_148359 : ordinaryPi (FullData.A.row (148359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1134841) := ⟨Elkies28.K28Z040.datum712.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148359 : Fin 149155) 1134841
    Elkies28.K28Z040.datum712.translatedRoot Elkies28.K28Z040.datum713.translatedRoot Elkies28.K28Z040.datum714.translatedRoot
    Elkies28.K28Z040.datum712.exponent Elkies28.K28Z040.datum713.exponent Elkies28.K28Z040.datum714.exponent
    Elkies28.K28Z040.datum712.root Elkies28.K28Z040.datum713.root Elkies28.K28Z040.datum714.root
    88129 88130 88131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum712 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum712 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum712 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum713 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum713 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum713 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum714 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum714 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum714 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148359) =
      [(88129, 2), (88130, 2), (88131, 2)])

/-- Fully split scalar CSR row 148360, above 1134863. -/
theorem row_148360 : ordinaryPi (FullData.A.row (148360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1134863) := ⟨Elkies28.K28Z040.datum715.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148360 : Fin 149155) 1134863
    Elkies28.K28Z040.datum715.translatedRoot Elkies28.K28Z040.datum716.translatedRoot Elkies28.K28Z040.datum717.translatedRoot
    Elkies28.K28Z040.datum715.exponent Elkies28.K28Z040.datum716.exponent Elkies28.K28Z040.datum717.exponent
    Elkies28.K28Z040.datum715.root Elkies28.K28Z040.datum716.root Elkies28.K28Z040.datum717.root
    88132 88133 88134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum715 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum715 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum715 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum716 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum716 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum716 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum717 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum717 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum717 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148360) =
      [(88132, 2), (88133, 2), (88134, 2)])

/-- Fully split scalar CSR row 148361, above 1135091. -/
theorem row_148361 : ordinaryPi (FullData.A.row (148361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135091) := ⟨Elkies28.K28Z040.datum729.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148361 : Fin 149155) 1135091
    Elkies28.K28Z040.datum729.translatedRoot Elkies28.K28Z040.datum730.translatedRoot Elkies28.K28Z040.datum731.translatedRoot
    Elkies28.K28Z040.datum729.exponent Elkies28.K28Z040.datum730.exponent Elkies28.K28Z040.datum731.exponent
    Elkies28.K28Z040.datum729.root Elkies28.K28Z040.datum730.root Elkies28.K28Z040.datum731.root
    88146 88147 88148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum729 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum729 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum729 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum730 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum730 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum730 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum731 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum731 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum731 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148361) =
      [(88146, 2), (88147, 2), (88148, 2)])

/-- Fully split scalar CSR row 148362, above 1135093. -/
theorem row_148362 : ordinaryPi (FullData.A.row (148362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135093) := ⟨Elkies28.K28Z040.datum732.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148362 : Fin 149155) 1135093
    Elkies28.K28Z040.datum732.translatedRoot Elkies28.K28Z040.datum733.translatedRoot Elkies28.K28Z040.datum734.translatedRoot
    Elkies28.K28Z040.datum732.exponent Elkies28.K28Z040.datum733.exponent Elkies28.K28Z040.datum734.exponent
    Elkies28.K28Z040.datum732.root Elkies28.K28Z040.datum733.root Elkies28.K28Z040.datum734.root
    88149 88150 88151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum732 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum732 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum732 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum733 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum733 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum733 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum734 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum734 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum734 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148362) =
      [(88149, 2), (88150, 2), (88151, 2)])

/-- Fully split scalar CSR row 148363, above 1135237. -/
theorem row_148363 : ordinaryPi (FullData.A.row (148363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135237) := ⟨Elkies28.K28Z040.datum741.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148363 : Fin 149155) 1135237
    Elkies28.K28Z040.datum741.translatedRoot Elkies28.K28Z040.datum742.translatedRoot Elkies28.K28Z040.datum743.translatedRoot
    Elkies28.K28Z040.datum741.exponent Elkies28.K28Z040.datum742.exponent Elkies28.K28Z040.datum743.exponent
    Elkies28.K28Z040.datum741.root Elkies28.K28Z040.datum742.root Elkies28.K28Z040.datum743.root
    88158 88159 88160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum741 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum741 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum741 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum742 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum742 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum742 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum743 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum743 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum743 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148363) =
      [(88158, 2), (88159, 2), (88160, 2)])

/-- Fully split scalar CSR row 148364, above 1135283. -/
theorem row_148364 : ordinaryPi (FullData.A.row (148364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135283) := ⟨Elkies28.K28Z040.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148364 : Fin 149155) 1135283
    Elkies28.K28Z040.datum746.translatedRoot Elkies28.K28Z040.datum747.translatedRoot Elkies28.K28Z040.datum748.translatedRoot
    Elkies28.K28Z040.datum746.exponent Elkies28.K28Z040.datum747.exponent Elkies28.K28Z040.datum748.exponent
    Elkies28.K28Z040.datum746.root Elkies28.K28Z040.datum747.root Elkies28.K28Z040.datum748.root
    88163 88164 88165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum746 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum746 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum746 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum747 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum747 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum747 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum748 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum748 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum748 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148364) =
      [(88163, 2), (88164, 2), (88165, 2)])

/-- Fully split scalar CSR row 148365, above 1135367. -/
theorem row_148365 : ordinaryPi (FullData.A.row (148365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135367) := ⟨Elkies28.K28Z040.datum752.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148365 : Fin 149155) 1135367
    Elkies28.K28Z040.datum752.translatedRoot Elkies28.K28Z040.datum753.translatedRoot Elkies28.K28Z040.datum754.translatedRoot
    Elkies28.K28Z040.datum752.exponent Elkies28.K28Z040.datum753.exponent Elkies28.K28Z040.datum754.exponent
    Elkies28.K28Z040.datum752.root Elkies28.K28Z040.datum753.root Elkies28.K28Z040.datum754.root
    88169 88170 88171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum752 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum752 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum752 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum753 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum753 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum753 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum754 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum754 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum754 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148365) =
      [(88169, 2), (88170, 2), (88171, 2)])

/-- Fully split scalar CSR row 148366, above 1135531. -/
theorem row_148366 : ordinaryPi (FullData.A.row (148366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135531) := ⟨Elkies28.K28Z040.datum759.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148366 : Fin 149155) 1135531
    Elkies28.K28Z040.datum759.translatedRoot Elkies28.K28Z040.datum760.translatedRoot Elkies28.K28Z040.datum761.translatedRoot
    Elkies28.K28Z040.datum759.exponent Elkies28.K28Z040.datum760.exponent Elkies28.K28Z040.datum761.exponent
    Elkies28.K28Z040.datum759.root Elkies28.K28Z040.datum760.root Elkies28.K28Z040.datum761.root
    88176 88177 88178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum759 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum759 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum759 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum760 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum760 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum760 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum761 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum761 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum761 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148366) =
      [(88176, 2), (88177, 2), (88178, 2)])

/-- Fully split scalar CSR row 148367, above 1135619. -/
theorem row_148367 : ordinaryPi (FullData.A.row (148367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135619) := ⟨Elkies28.K28Z040.datum763.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148367 : Fin 149155) 1135619
    Elkies28.K28Z040.datum763.translatedRoot Elkies28.K28Z040.datum764.translatedRoot Elkies28.K28Z040.datum765.translatedRoot
    Elkies28.K28Z040.datum763.exponent Elkies28.K28Z040.datum764.exponent Elkies28.K28Z040.datum765.exponent
    Elkies28.K28Z040.datum763.root Elkies28.K28Z040.datum764.root Elkies28.K28Z040.datum765.root
    88180 88181 88182
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum763 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum763 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum763 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum764 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum764 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum764 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum765 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum765 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum765 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88182, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148367) =
      [(88180, 2), (88181, 2), (88182, 2)])

/-- Fully split scalar CSR row 148368, above 1135633. -/
theorem row_148368 : ordinaryPi (FullData.A.row (148368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135633) := ⟨Elkies28.K28Z040.datum766.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148368 : Fin 149155) 1135633
    Elkies28.K28Z040.datum766.translatedRoot Elkies28.K28Z040.datum767.translatedRoot Elkies28.K28Z040.datum768.translatedRoot
    Elkies28.K28Z040.datum766.exponent Elkies28.K28Z040.datum767.exponent Elkies28.K28Z040.datum768.exponent
    Elkies28.K28Z040.datum766.root Elkies28.K28Z040.datum767.root Elkies28.K28Z040.datum768.root
    88183 88184 88185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum766 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum766 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum766 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum767 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum767 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum767 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum768 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum768 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum768 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148368) =
      [(88183, 2), (88184, 2), (88185, 2)])

/-- Fully split scalar CSR row 148369, above 1135657. -/
theorem row_148369 : ordinaryPi (FullData.A.row (148369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135657) := ⟨Elkies28.K28Z040.datum770.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148369 : Fin 149155) 1135657
    Elkies28.K28Z040.datum770.translatedRoot Elkies28.K28Z040.datum771.translatedRoot Elkies28.K28Z040.datum772.translatedRoot
    Elkies28.K28Z040.datum770.exponent Elkies28.K28Z040.datum771.exponent Elkies28.K28Z040.datum772.exponent
    Elkies28.K28Z040.datum770.root Elkies28.K28Z040.datum771.root Elkies28.K28Z040.datum772.root
    88187 88188 88189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum770 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum770 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum770 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum771 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum771 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum771 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum772 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum772 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum772 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148369) =
      [(88187, 2), (88188, 2), (88189, 2)])

/-- Fully split scalar CSR row 148370, above 1135721. -/
theorem row_148370 : ordinaryPi (FullData.A.row (148370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135721) := ⟨Elkies28.K28Z040.datum776.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148370 : Fin 149155) 1135721
    Elkies28.K28Z040.datum776.translatedRoot Elkies28.K28Z040.datum777.translatedRoot Elkies28.K28Z040.datum778.translatedRoot
    Elkies28.K28Z040.datum776.exponent Elkies28.K28Z040.datum777.exponent Elkies28.K28Z040.datum778.exponent
    Elkies28.K28Z040.datum776.root Elkies28.K28Z040.datum777.root Elkies28.K28Z040.datum778.root
    88193 88194 88195
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum776 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum776 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum776 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum777 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum777 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum777 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum778 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum778 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum778 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88195, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148370) =
      [(88193, 2), (88194, 2), (88195, 2)])

/-- Fully split scalar CSR row 148371, above 1135733. -/
theorem row_148371 : ordinaryPi (FullData.A.row (148371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135733) := ⟨Elkies28.K28Z040.datum779.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148371 : Fin 149155) 1135733
    Elkies28.K28Z040.datum779.translatedRoot Elkies28.K28Z040.datum780.translatedRoot Elkies28.K28Z040.datum781.translatedRoot
    Elkies28.K28Z040.datum779.exponent Elkies28.K28Z040.datum780.exponent Elkies28.K28Z040.datum781.exponent
    Elkies28.K28Z040.datum779.root Elkies28.K28Z040.datum780.root Elkies28.K28Z040.datum781.root
    88196 88197 88198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum779 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum779 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum779 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum780 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum780 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum780 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum781 ∈ Elkies28.K28C440.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum781 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum781 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148371) =
      [(88196, 2), (88197, 2), (88198, 2)])

/-- Fully split scalar CSR row 148372, above 1135861. -/
theorem row_148372 : ordinaryPi (FullData.A.row (148372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135861) := ⟨Elkies28.K28Z040.datum785.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148372 : Fin 149155) 1135861
    Elkies28.K28Z040.datum785.translatedRoot Elkies28.K28Z040.datum786.translatedRoot Elkies28.K28Z040.datum787.translatedRoot
    Elkies28.K28Z040.datum785.exponent Elkies28.K28Z040.datum786.exponent Elkies28.K28Z040.datum787.exponent
    Elkies28.K28Z040.datum785.root Elkies28.K28Z040.datum786.root Elkies28.K28Z040.datum787.root
    88202 88203 88204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum785 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum785 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum785 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum786 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum786 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum786 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum787 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum787 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum787 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148372) =
      [(88202, 2), (88203, 2), (88204, 2)])

/-- Fully split scalar CSR row 148373, above 1135879. -/
theorem row_148373 : ordinaryPi (FullData.A.row (148373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135879) := ⟨Elkies28.K28Z040.datum789.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148373 : Fin 149155) 1135879
    Elkies28.K28Z040.datum789.translatedRoot Elkies28.K28Z040.datum790.translatedRoot Elkies28.K28Z040.datum791.translatedRoot
    Elkies28.K28Z040.datum789.exponent Elkies28.K28Z040.datum790.exponent Elkies28.K28Z040.datum791.exponent
    Elkies28.K28Z040.datum789.root Elkies28.K28Z040.datum790.root Elkies28.K28Z040.datum791.root
    88206 88207 88208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum789 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum789 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum789 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum790 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum790 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum790 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum791 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum791 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum791 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148373) =
      [(88206, 2), (88207, 2), (88208, 2)])

/-- Fully split scalar CSR row 148374, above 1135891. -/
theorem row_148374 : ordinaryPi (FullData.A.row (148374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135891) := ⟨Elkies28.K28Z040.datum792.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148374 : Fin 149155) 1135891
    Elkies28.K28Z040.datum792.translatedRoot Elkies28.K28Z040.datum793.translatedRoot Elkies28.K28Z040.datum794.translatedRoot
    Elkies28.K28Z040.datum792.exponent Elkies28.K28Z040.datum793.exponent Elkies28.K28Z040.datum794.exponent
    Elkies28.K28Z040.datum792.root Elkies28.K28Z040.datum793.root Elkies28.K28Z040.datum794.root
    88209 88210 88211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum792 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum792 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum792 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum793 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum793 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum793 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum794 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum794 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum794 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148374) =
      [(88209, 2), (88210, 2), (88211, 2)])

/-- Fully split scalar CSR row 148375, above 1135951. -/
theorem row_148375 : ordinaryPi (FullData.A.row (148375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135951) := ⟨Elkies28.K28Z040.datum798.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148375 : Fin 149155) 1135951
    Elkies28.K28Z040.datum798.translatedRoot Elkies28.K28Z040.datum799.translatedRoot Elkies28.K28Z040.datum800.translatedRoot
    Elkies28.K28Z040.datum798.exponent Elkies28.K28Z040.datum799.exponent Elkies28.K28Z040.datum800.exponent
    Elkies28.K28Z040.datum798.root Elkies28.K28Z040.datum799.root Elkies28.K28Z040.datum800.root
    88215 88216 88217
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum798 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum798 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum798 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum799 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum799 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum799 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum800 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum800 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum800 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88217, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148375) =
      [(88215, 2), (88216, 2), (88217, 2)])

/-- Fully split scalar CSR row 148376, above 1135997. -/
theorem row_148376 : ordinaryPi (FullData.A.row (148376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1135997) := ⟨Elkies28.K28Z040.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148376 : Fin 149155) 1135997
    Elkies28.K28Z040.datum803.translatedRoot Elkies28.K28Z040.datum804.translatedRoot Elkies28.K28Z040.datum805.translatedRoot
    Elkies28.K28Z040.datum803.exponent Elkies28.K28Z040.datum804.exponent Elkies28.K28Z040.datum805.exponent
    Elkies28.K28Z040.datum803.root Elkies28.K28Z040.datum804.root Elkies28.K28Z040.datum805.root
    88220 88221 88222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum803 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum803 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum803 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum804 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum804 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum804 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum805 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum805 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum805 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148376) =
      [(88220, 2), (88221, 2), (88222, 2)])

/-- Fully split scalar CSR row 148377, above 1136081. -/
theorem row_148377 : ordinaryPi (FullData.A.row (148377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1136081) := ⟨Elkies28.K28Z040.datum808.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148377 : Fin 149155) 1136081
    Elkies28.K28Z040.datum808.translatedRoot Elkies28.K28Z040.datum809.translatedRoot Elkies28.K28Z040.datum810.translatedRoot
    Elkies28.K28Z040.datum808.exponent Elkies28.K28Z040.datum809.exponent Elkies28.K28Z040.datum810.exponent
    Elkies28.K28Z040.datum808.root Elkies28.K28Z040.datum809.root Elkies28.K28Z040.datum810.root
    88225 88226 88227
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum808 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum808 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum808 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum809 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum809 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum809 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum810 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum810 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum810 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88227, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148377) =
      [(88225, 2), (88226, 2), (88227, 2)])

/-- Fully split scalar CSR row 148378, above 1136153. -/
theorem row_148378 : ordinaryPi (FullData.A.row (148378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1136153) := ⟨Elkies28.K28Z040.datum814.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148378 : Fin 149155) 1136153
    Elkies28.K28Z040.datum814.translatedRoot Elkies28.K28Z040.datum815.translatedRoot Elkies28.K28Z040.datum816.translatedRoot
    Elkies28.K28Z040.datum814.exponent Elkies28.K28Z040.datum815.exponent Elkies28.K28Z040.datum816.exponent
    Elkies28.K28Z040.datum814.root Elkies28.K28Z040.datum815.root Elkies28.K28Z040.datum816.root
    88231 88232 88233
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum814 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum814 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum814 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum815 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum815 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum815 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum816 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum816 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum816 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88233, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148378) =
      [(88231, 2), (88232, 2), (88233, 2)])

/-- Fully split scalar CSR row 148379, above 1136287. -/
theorem row_148379 : ordinaryPi (FullData.A.row (148379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1136287) := ⟨Elkies28.K28Z040.datum823.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148379 : Fin 149155) 1136287
    Elkies28.K28Z040.datum823.translatedRoot Elkies28.K28Z040.datum824.translatedRoot Elkies28.K28Z040.datum825.translatedRoot
    Elkies28.K28Z040.datum823.exponent Elkies28.K28Z040.datum824.exponent Elkies28.K28Z040.datum825.exponent
    Elkies28.K28Z040.datum823.root Elkies28.K28Z040.datum824.root Elkies28.K28Z040.datum825.root
    88240 88241 88242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum823 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum823 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum823 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum824 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum824 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum824 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum825 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum825 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum825 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148379) =
      [(88240, 2), (88241, 2), (88242, 2)])

/-- Fully split scalar CSR row 148380, above 1136327. -/
theorem row_148380 : ordinaryPi (FullData.A.row (148380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1136327) := ⟨Elkies28.K28Z040.datum827.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148380 : Fin 149155) 1136327
    Elkies28.K28Z040.datum827.translatedRoot Elkies28.K28Z040.datum828.translatedRoot Elkies28.K28Z040.datum829.translatedRoot
    Elkies28.K28Z040.datum827.exponent Elkies28.K28Z040.datum828.exponent Elkies28.K28Z040.datum829.exponent
    Elkies28.K28Z040.datum827.root Elkies28.K28Z040.datum828.root Elkies28.K28Z040.datum829.root
    88244 88245 88246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum827 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum827 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum827 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum828 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum828 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum828 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum829 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum829 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum829 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148380) =
      [(88244, 2), (88245, 2), (88246, 2)])

/-- Fully split scalar CSR row 148381, above 1136383. -/
theorem row_148381 : ordinaryPi (FullData.A.row (148381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1136383) := ⟨Elkies28.K28Z040.datum832.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148381 : Fin 149155) 1136383
    Elkies28.K28Z040.datum832.translatedRoot Elkies28.K28Z040.datum833.translatedRoot Elkies28.K28Z040.datum834.translatedRoot
    Elkies28.K28Z040.datum832.exponent Elkies28.K28Z040.datum833.exponent Elkies28.K28Z040.datum834.exponent
    Elkies28.K28Z040.datum832.root Elkies28.K28Z040.datum833.root Elkies28.K28Z040.datum834.root
    88249 88250 88251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum832 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum832 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum832 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum833 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum833 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum833 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum834 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum834 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum834 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148381) =
      [(88249, 2), (88250, 2), (88251, 2)])

/-- Fully split scalar CSR row 148382, above 1136557. -/
theorem row_148382 : ordinaryPi (FullData.A.row (148382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1136557) := ⟨Elkies28.K28Z040.datum842.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148382 : Fin 149155) 1136557
    Elkies28.K28Z040.datum842.translatedRoot Elkies28.K28Z040.datum843.translatedRoot Elkies28.K28Z040.datum844.translatedRoot
    Elkies28.K28Z040.datum842.exponent Elkies28.K28Z040.datum843.exponent Elkies28.K28Z040.datum844.exponent
    Elkies28.K28Z040.datum842.root Elkies28.K28Z040.datum843.root Elkies28.K28Z040.datum844.root
    88259 88260 88261
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum842 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum842 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum842 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum843 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum843 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum843 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum844 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum844 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum844 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88261, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148382) =
      [(88259, 2), (88260, 2), (88261, 2)])

/-- Fully split scalar CSR row 148383, above 1136617. -/
theorem row_148383 : ordinaryPi (FullData.A.row (148383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1136617) := ⟨Elkies28.K28Z040.datum848.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148383 : Fin 149155) 1136617
    Elkies28.K28Z040.datum848.translatedRoot Elkies28.K28Z040.datum849.translatedRoot Elkies28.K28Z040.datum850.translatedRoot
    Elkies28.K28Z040.datum848.exponent Elkies28.K28Z040.datum849.exponent Elkies28.K28Z040.datum850.exponent
    Elkies28.K28Z040.datum848.root Elkies28.K28Z040.datum849.root Elkies28.K28Z040.datum850.root
    88265 88266 88267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum848 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum848 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum848 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum849 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum849 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum849 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum850 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum850 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum850 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148383) =
      [(88265, 2), (88266, 2), (88267, 2)])

/-- Fully split scalar CSR row 148384, above 1136627. -/
theorem row_148384 : ordinaryPi (FullData.A.row (148384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1136627) := ⟨Elkies28.K28Z040.datum851.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148384 : Fin 149155) 1136627
    Elkies28.K28Z040.datum851.translatedRoot Elkies28.K28Z040.datum852.translatedRoot Elkies28.K28Z040.datum853.translatedRoot
    Elkies28.K28Z040.datum851.exponent Elkies28.K28Z040.datum852.exponent Elkies28.K28Z040.datum853.exponent
    Elkies28.K28Z040.datum851.root Elkies28.K28Z040.datum852.root Elkies28.K28Z040.datum853.root
    88268 88269 88270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum851 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum851 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum851 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum852 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum852 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum852 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum853 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum853 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum853 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148384) =
      [(88268, 2), (88269, 2), (88270, 2)])

/-- Fully split scalar CSR row 148385, above 1136951. -/
theorem row_148385 : ordinaryPi (FullData.A.row (148385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1136951) := ⟨Elkies28.K28Z040.datum867.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148385 : Fin 149155) 1136951
    Elkies28.K28Z040.datum867.translatedRoot Elkies28.K28Z040.datum868.translatedRoot Elkies28.K28Z040.datum869.translatedRoot
    Elkies28.K28Z040.datum867.exponent Elkies28.K28Z040.datum868.exponent Elkies28.K28Z040.datum869.exponent
    Elkies28.K28Z040.datum867.root Elkies28.K28Z040.datum868.root Elkies28.K28Z040.datum869.root
    88284 88285 88286
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum867 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum867 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum867 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum868 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum868 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum868 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum869 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum869 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum869 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88286, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148385) =
      [(88284, 2), (88285, 2), (88286, 2)])

/-- Fully split scalar CSR row 148386, above 1136983. -/
theorem row_148386 : ordinaryPi (FullData.A.row (148386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1136983) := ⟨Elkies28.K28Z040.datum872.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148386 : Fin 149155) 1136983
    Elkies28.K28Z040.datum872.translatedRoot Elkies28.K28Z040.datum873.translatedRoot Elkies28.K28Z040.datum874.translatedRoot
    Elkies28.K28Z040.datum872.exponent Elkies28.K28Z040.datum873.exponent Elkies28.K28Z040.datum874.exponent
    Elkies28.K28Z040.datum872.root Elkies28.K28Z040.datum873.root Elkies28.K28Z040.datum874.root
    88289 88290 88291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum872 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum872 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum872 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum873 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum873 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum873 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum874 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum874 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum874 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148386) =
      [(88289, 2), (88290, 2), (88291, 2)])

/-- Fully split scalar CSR row 148387, above 1137109. -/
theorem row_148387 : ordinaryPi (FullData.A.row (148387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1137109) := ⟨Elkies28.K28Z040.datum876.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148387 : Fin 149155) 1137109
    Elkies28.K28Z040.datum876.translatedRoot Elkies28.K28Z040.datum877.translatedRoot Elkies28.K28Z040.datum878.translatedRoot
    Elkies28.K28Z040.datum876.exponent Elkies28.K28Z040.datum877.exponent Elkies28.K28Z040.datum878.exponent
    Elkies28.K28Z040.datum876.root Elkies28.K28Z040.datum877.root Elkies28.K28Z040.datum878.root
    88293 88294 88295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum876 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum876 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum876 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum877 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum877 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum877 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum878 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum878 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum878 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148387) =
      [(88293, 2), (88294, 2), (88295, 2)])

/-- Fully split scalar CSR row 148388, above 1137527. -/
theorem row_148388 : ordinaryPi (FullData.A.row (148388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1137527) := ⟨Elkies28.K28Z040.datum894.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148388 : Fin 149155) 1137527
    Elkies28.K28Z040.datum894.translatedRoot Elkies28.K28Z040.datum895.translatedRoot Elkies28.K28Z040.datum896.translatedRoot
    Elkies28.K28Z040.datum894.exponent Elkies28.K28Z040.datum895.exponent Elkies28.K28Z040.datum896.exponent
    Elkies28.K28Z040.datum894.root Elkies28.K28Z040.datum895.root Elkies28.K28Z040.datum896.root
    88311 88312 88313
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum894 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum894 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum894 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum895 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum895 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum895 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum896 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum896 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum896 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88313, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148388) =
      [(88311, 2), (88312, 2), (88313, 2)])

/-- Fully split scalar CSR row 148389, above 1137613. -/
theorem row_148389 : ordinaryPi (FullData.A.row (148389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1137613) := ⟨Elkies28.K28Z040.datum898.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148389 : Fin 149155) 1137613
    Elkies28.K28Z040.datum898.translatedRoot Elkies28.K28Z040.datum899.translatedRoot Elkies28.K28Z040.datum900.translatedRoot
    Elkies28.K28Z040.datum898.exponent Elkies28.K28Z040.datum899.exponent Elkies28.K28Z040.datum900.exponent
    Elkies28.K28Z040.datum898.root Elkies28.K28Z040.datum899.root Elkies28.K28Z040.datum900.root
    88315 88316 88317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum898 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum898 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum898 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum899 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum899 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum899 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum900 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum900 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum900 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148389) =
      [(88315, 2), (88316, 2), (88317, 2)])

/-- Fully split scalar CSR row 148390, above 1137707. -/
theorem row_148390 : ordinaryPi (FullData.A.row (148390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1137707) := ⟨Elkies28.K28Z040.datum904.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148390 : Fin 149155) 1137707
    Elkies28.K28Z040.datum904.translatedRoot Elkies28.K28Z040.datum905.translatedRoot Elkies28.K28Z040.datum906.translatedRoot
    Elkies28.K28Z040.datum904.exponent Elkies28.K28Z040.datum905.exponent Elkies28.K28Z040.datum906.exponent
    Elkies28.K28Z040.datum904.root Elkies28.K28Z040.datum905.root Elkies28.K28Z040.datum906.root
    88321 88322 88323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum904 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum904 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum904 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum905 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum905 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum905 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum906 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum906 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum906 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148390) =
      [(88321, 2), (88322, 2), (88323, 2)])

/-- Fully split scalar CSR row 148391, above 1137733. -/
theorem row_148391 : ordinaryPi (FullData.A.row (148391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1137733) := ⟨Elkies28.K28Z040.datum907.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148391 : Fin 149155) 1137733
    Elkies28.K28Z040.datum907.translatedRoot Elkies28.K28Z040.datum908.translatedRoot Elkies28.K28Z040.datum909.translatedRoot
    Elkies28.K28Z040.datum907.exponent Elkies28.K28Z040.datum908.exponent Elkies28.K28Z040.datum909.exponent
    Elkies28.K28Z040.datum907.root Elkies28.K28Z040.datum908.root Elkies28.K28Z040.datum909.root
    88324 88325 88326
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum907 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum907 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum907 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum908 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum908 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum908 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum909 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum909 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum909 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88326, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148391) =
      [(88324, 2), (88325, 2), (88326, 2)])

/-- Fully split scalar CSR row 148392, above 1137743. -/
theorem row_148392 : ordinaryPi (FullData.A.row (148392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1137743) := ⟨Elkies28.K28Z040.datum910.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148392 : Fin 149155) 1137743
    Elkies28.K28Z040.datum910.translatedRoot Elkies28.K28Z040.datum911.translatedRoot Elkies28.K28Z040.datum912.translatedRoot
    Elkies28.K28Z040.datum910.exponent Elkies28.K28Z040.datum911.exponent Elkies28.K28Z040.datum912.exponent
    Elkies28.K28Z040.datum910.root Elkies28.K28Z040.datum911.root Elkies28.K28Z040.datum912.root
    88327 88328 88329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum910 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum910 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum910 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum911 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum911 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum911 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum912 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum912 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum912 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148392) =
      [(88327, 2), (88328, 2), (88329, 2)])

/-- Fully split scalar CSR row 148393, above 1137859. -/
theorem row_148393 : ordinaryPi (FullData.A.row (148393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1137859) := ⟨Elkies28.K28Z040.datum919.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148393 : Fin 149155) 1137859
    Elkies28.K28Z040.datum919.translatedRoot Elkies28.K28Z040.datum920.translatedRoot Elkies28.K28Z040.datum921.translatedRoot
    Elkies28.K28Z040.datum919.exponent Elkies28.K28Z040.datum920.exponent Elkies28.K28Z040.datum921.exponent
    Elkies28.K28Z040.datum919.root Elkies28.K28Z040.datum920.root Elkies28.K28Z040.datum921.root
    88336 88337 88338
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum919 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum919 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum919 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum920 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum920 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum920 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum921 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum921 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum921 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88338, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148393) =
      [(88336, 2), (88337, 2), (88338, 2)])

/-- Fully split scalar CSR row 148394, above 1137881. -/
theorem row_148394 : ordinaryPi (FullData.A.row (148394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1137881) := ⟨Elkies28.K28Z040.datum924.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148394 : Fin 149155) 1137881
    Elkies28.K28Z040.datum924.translatedRoot Elkies28.K28Z040.datum925.translatedRoot Elkies28.K28Z040.datum926.translatedRoot
    Elkies28.K28Z040.datum924.exponent Elkies28.K28Z040.datum925.exponent Elkies28.K28Z040.datum926.exponent
    Elkies28.K28Z040.datum924.root Elkies28.K28Z040.datum925.root Elkies28.K28Z040.datum926.root
    88341 88342 88343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum924 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum924 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum924 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum925 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum925 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum925 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum926 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum926 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum926 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148394) =
      [(88341, 2), (88342, 2), (88343, 2)])

/-- Fully split scalar CSR row 148395, above 1137937. -/
theorem row_148395 : ordinaryPi (FullData.A.row (148395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1137937) := ⟨Elkies28.K28Z040.datum929.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148395 : Fin 149155) 1137937
    Elkies28.K28Z040.datum929.translatedRoot Elkies28.K28Z040.datum930.translatedRoot Elkies28.K28Z040.datum931.translatedRoot
    Elkies28.K28Z040.datum929.exponent Elkies28.K28Z040.datum930.exponent Elkies28.K28Z040.datum931.exponent
    Elkies28.K28Z040.datum929.root Elkies28.K28Z040.datum930.root Elkies28.K28Z040.datum931.root
    88346 88347 88348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum929 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum929 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum929 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum930 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum930 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum930 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum931 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum931 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum931 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148395) =
      [(88346, 2), (88347, 2), (88348, 2)])

/-- Fully split scalar CSR row 148396, above 1137959. -/
theorem row_148396 : ordinaryPi (FullData.A.row (148396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1137959) := ⟨Elkies28.K28Z040.datum933.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148396 : Fin 149155) 1137959
    Elkies28.K28Z040.datum933.translatedRoot Elkies28.K28Z040.datum934.translatedRoot Elkies28.K28Z040.datum935.translatedRoot
    Elkies28.K28Z040.datum933.exponent Elkies28.K28Z040.datum934.exponent Elkies28.K28Z040.datum935.exponent
    Elkies28.K28Z040.datum933.root Elkies28.K28Z040.datum934.root Elkies28.K28Z040.datum935.root
    88350 88351 88352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum933 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum933 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum933 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum934 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum934 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum934 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum935 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum935 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum935 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148396) =
      [(88350, 2), (88351, 2), (88352, 2)])

/-- Fully split scalar CSR row 148397, above 1137977. -/
theorem row_148397 : ordinaryPi (FullData.A.row (148397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1137977) := ⟨Elkies28.K28Z040.datum936.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148397 : Fin 149155) 1137977
    Elkies28.K28Z040.datum936.translatedRoot Elkies28.K28Z040.datum937.translatedRoot Elkies28.K28Z040.datum938.translatedRoot
    Elkies28.K28Z040.datum936.exponent Elkies28.K28Z040.datum937.exponent Elkies28.K28Z040.datum938.exponent
    Elkies28.K28Z040.datum936.root Elkies28.K28Z040.datum937.root Elkies28.K28Z040.datum938.root
    88353 88354 88355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum936 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum936 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum936 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum937 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum937 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum937 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum938 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum938 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum938 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148397) =
      [(88353, 2), (88354, 2), (88355, 2)])

/-- Fully split scalar CSR row 148398, above 1137991. -/
theorem row_148398 : ordinaryPi (FullData.A.row (148398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1137991) := ⟨Elkies28.K28Z040.datum939.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148398 : Fin 149155) 1137991
    Elkies28.K28Z040.datum939.translatedRoot Elkies28.K28Z040.datum940.translatedRoot Elkies28.K28Z040.datum941.translatedRoot
    Elkies28.K28Z040.datum939.exponent Elkies28.K28Z040.datum940.exponent Elkies28.K28Z040.datum941.exponent
    Elkies28.K28Z040.datum939.root Elkies28.K28Z040.datum940.root Elkies28.K28Z040.datum941.root
    88356 88357 88358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum939 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum939 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum939 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum940 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum940 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum940 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum941 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum941 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum941 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148398) =
      [(88356, 2), (88357, 2), (88358, 2)])

/-- Fully split scalar CSR row 148399, above 1138061. -/
theorem row_148399 : ordinaryPi (FullData.A.row (148399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1138061) := ⟨Elkies28.K28Z040.datum942.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148399 : Fin 149155) 1138061
    Elkies28.K28Z040.datum942.translatedRoot Elkies28.K28Z040.datum943.translatedRoot Elkies28.K28Z040.datum944.translatedRoot
    Elkies28.K28Z040.datum942.exponent Elkies28.K28Z040.datum943.exponent Elkies28.K28Z040.datum944.exponent
    Elkies28.K28Z040.datum942.root Elkies28.K28Z040.datum943.root Elkies28.K28Z040.datum944.root
    88359 88360 88361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum942 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum942 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum942 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum943 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum943 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum943 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum944 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum944 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum944 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148399) =
      [(88359, 2), (88360, 2), (88361, 2)])

/-- Fully split scalar CSR row 148400, above 1138097. -/
theorem row_148400 : ordinaryPi (FullData.A.row (148400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1138097) := ⟨Elkies28.K28Z040.datum945.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148400 : Fin 149155) 1138097
    Elkies28.K28Z040.datum945.translatedRoot Elkies28.K28Z040.datum946.translatedRoot Elkies28.K28Z040.datum947.translatedRoot
    Elkies28.K28Z040.datum945.exponent Elkies28.K28Z040.datum946.exponent Elkies28.K28Z040.datum947.exponent
    Elkies28.K28Z040.datum945.root Elkies28.K28Z040.datum946.root Elkies28.K28Z040.datum947.root
    88362 88363 88364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum945 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum945 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum945 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum946 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum946 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum946 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum947 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum947 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum947 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148400) =
      [(88362, 2), (88363, 2), (88364, 2)])

/-- Fully split scalar CSR row 148401, above 1138639. -/
theorem row_148401 : ordinaryPi (FullData.A.row (148401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1138639) := ⟨Elkies28.K28Z040.datum962.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148401 : Fin 149155) 1138639
    Elkies28.K28Z040.datum962.translatedRoot Elkies28.K28Z040.datum963.translatedRoot Elkies28.K28Z040.datum964.translatedRoot
    Elkies28.K28Z040.datum962.exponent Elkies28.K28Z040.datum963.exponent Elkies28.K28Z040.datum964.exponent
    Elkies28.K28Z040.datum962.root Elkies28.K28Z040.datum963.root Elkies28.K28Z040.datum964.root
    88379 88380 88381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum962 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum962 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum962 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum963 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum963 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum963 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum964 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum964 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum964 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148401) =
      [(88379, 2), (88380, 2), (88381, 2)])

/-- Fully split scalar CSR row 148402, above 1138681. -/
theorem row_148402 : ordinaryPi (FullData.A.row (148402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1138681) := ⟨Elkies28.K28Z040.datum969.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148402 : Fin 149155) 1138681
    Elkies28.K28Z040.datum969.translatedRoot Elkies28.K28Z040.datum970.translatedRoot Elkies28.K28Z040.datum971.translatedRoot
    Elkies28.K28Z040.datum969.exponent Elkies28.K28Z040.datum970.exponent Elkies28.K28Z040.datum971.exponent
    Elkies28.K28Z040.datum969.root Elkies28.K28Z040.datum970.root Elkies28.K28Z040.datum971.root
    88386 88387 88388
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum969 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum969 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum969 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum970 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum970 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum970 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum971 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum971 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum971 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88388, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148402) =
      [(88386, 2), (88387, 2), (88388, 2)])

/-- Fully split scalar CSR row 148403, above 1138751. -/
theorem row_148403 : ordinaryPi (FullData.A.row (148403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1138751) := ⟨Elkies28.K28Z040.datum976.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148403 : Fin 149155) 1138751
    Elkies28.K28Z040.datum976.translatedRoot Elkies28.K28Z040.datum977.translatedRoot Elkies28.K28Z040.datum978.translatedRoot
    Elkies28.K28Z040.datum976.exponent Elkies28.K28Z040.datum977.exponent Elkies28.K28Z040.datum978.exponent
    Elkies28.K28Z040.datum976.root Elkies28.K28Z040.datum977.root Elkies28.K28Z040.datum978.root
    88393 88394 88395
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum976 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum976 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum976 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum977 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum977 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum977 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum978 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum978 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum978 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88395, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148403) =
      [(88393, 2), (88394, 2), (88395, 2)])

/-- Fully split scalar CSR row 148404, above 1138777. -/
theorem row_148404 : ordinaryPi (FullData.A.row (148404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1138777) := ⟨Elkies28.K28Z040.datum981.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148404 : Fin 149155) 1138777
    Elkies28.K28Z040.datum981.translatedRoot Elkies28.K28Z040.datum982.translatedRoot Elkies28.K28Z040.datum983.translatedRoot
    Elkies28.K28Z040.datum981.exponent Elkies28.K28Z040.datum982.exponent Elkies28.K28Z040.datum983.exponent
    Elkies28.K28Z040.datum981.root Elkies28.K28Z040.datum982.root Elkies28.K28Z040.datum983.root
    88398 88399 88400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum981 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum981 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum981 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum982 ∈ Elkies28.K28C441.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum982 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum982 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum983 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum983 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum983 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148404) =
      [(88398, 2), (88399, 2), (88400, 2)])

/-- Fully split scalar CSR row 148405, above 1139353. -/
theorem row_148405 : ordinaryPi (FullData.A.row (148405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1139353) := ⟨Elkies28.K28Z041.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148405 : Fin 149155) 1139353
    Elkies28.K28Z041.datum010.translatedRoot Elkies28.K28Z041.datum011.translatedRoot Elkies28.K28Z041.datum012.translatedRoot
    Elkies28.K28Z041.datum010.exponent Elkies28.K28Z041.datum011.exponent Elkies28.K28Z041.datum012.exponent
    Elkies28.K28Z041.datum010.root Elkies28.K28Z041.datum011.root Elkies28.K28Z041.datum012.root
    88427 88428 88429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum010 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum010 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum010 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum011 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum011 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum011 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum012 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum012 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum012 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148405) =
      [(88427, 2), (88428, 2), (88429, 2)])

/-- Fully split scalar CSR row 148406, above 1139483. -/
theorem row_148406 : ordinaryPi (FullData.A.row (148406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1139483) := ⟨Elkies28.K28Z041.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148406 : Fin 149155) 1139483
    Elkies28.K28Z041.datum016.translatedRoot Elkies28.K28Z041.datum017.translatedRoot Elkies28.K28Z041.datum018.translatedRoot
    Elkies28.K28Z041.datum016.exponent Elkies28.K28Z041.datum017.exponent Elkies28.K28Z041.datum018.exponent
    Elkies28.K28Z041.datum016.root Elkies28.K28Z041.datum017.root Elkies28.K28Z041.datum018.root
    88433 88434 88435
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum016 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum016 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum016 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum017 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum017 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum017 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum018 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum018 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum018 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88435, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148406) =
      [(88433, 2), (88434, 2), (88435, 2)])

/-- Fully split scalar CSR row 148407, above 1139519. -/
theorem row_148407 : ordinaryPi (FullData.A.row (148407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1139519) := ⟨Elkies28.K28Z041.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148407 : Fin 149155) 1139519
    Elkies28.K28Z041.datum021.translatedRoot Elkies28.K28Z041.datum022.translatedRoot Elkies28.K28Z041.datum023.translatedRoot
    Elkies28.K28Z041.datum021.exponent Elkies28.K28Z041.datum022.exponent Elkies28.K28Z041.datum023.exponent
    Elkies28.K28Z041.datum021.root Elkies28.K28Z041.datum022.root Elkies28.K28Z041.datum023.root
    88438 88439 88440
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum021 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum021 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum021 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum022 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum022 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum022 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum023 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum023 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum023 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88440, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148407) =
      [(88438, 2), (88439, 2), (88440, 2)])

/-- Fully split scalar CSR row 148408, above 1139549. -/
theorem row_148408 : ordinaryPi (FullData.A.row (148408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1139549) := ⟨Elkies28.K28Z041.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148408 : Fin 149155) 1139549
    Elkies28.K28Z041.datum027.translatedRoot Elkies28.K28Z041.datum028.translatedRoot Elkies28.K28Z041.datum029.translatedRoot
    Elkies28.K28Z041.datum027.exponent Elkies28.K28Z041.datum028.exponent Elkies28.K28Z041.datum029.exponent
    Elkies28.K28Z041.datum027.root Elkies28.K28Z041.datum028.root Elkies28.K28Z041.datum029.root
    88444 88445 88446
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum027 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum027 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum027 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum028 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum028 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum028 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum029 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum029 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum029 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88446, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148408) =
      [(88444, 2), (88445, 2), (88446, 2)])

/-- Fully split scalar CSR row 148409, above 1139681. -/
theorem row_148409 : ordinaryPi (FullData.A.row (148409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1139681) := ⟨Elkies28.K28Z041.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148409 : Fin 149155) 1139681
    Elkies28.K28Z041.datum031.translatedRoot Elkies28.K28Z041.datum032.translatedRoot Elkies28.K28Z041.datum033.translatedRoot
    Elkies28.K28Z041.datum031.exponent Elkies28.K28Z041.datum032.exponent Elkies28.K28Z041.datum033.exponent
    Elkies28.K28Z041.datum031.root Elkies28.K28Z041.datum032.root Elkies28.K28Z041.datum033.root
    88448 88449 88450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum031 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum031 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum031 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum032 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum032 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum032 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum033 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum033 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum033 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148409) =
      [(88448, 2), (88449, 2), (88450, 2)])

/-- Fully split scalar CSR row 148410, above 1139771. -/
theorem row_148410 : ordinaryPi (FullData.A.row (148410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1139771) := ⟨Elkies28.K28Z041.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148410 : Fin 149155) 1139771
    Elkies28.K28Z041.datum038.translatedRoot Elkies28.K28Z041.datum039.translatedRoot Elkies28.K28Z041.datum040.translatedRoot
    Elkies28.K28Z041.datum038.exponent Elkies28.K28Z041.datum039.exponent Elkies28.K28Z041.datum040.exponent
    Elkies28.K28Z041.datum038.root Elkies28.K28Z041.datum039.root Elkies28.K28Z041.datum040.root
    88455 88456 88457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum038 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum038 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum038 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum039 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum039 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum039 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum040 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum040 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum040 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148410) =
      [(88455, 2), (88456, 2), (88457, 2)])

/-- Fully split scalar CSR row 148411, above 1139869. -/
theorem row_148411 : ordinaryPi (FullData.A.row (148411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1139869) := ⟨Elkies28.K28Z041.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148411 : Fin 149155) 1139869
    Elkies28.K28Z041.datum047.translatedRoot Elkies28.K28Z041.datum048.translatedRoot Elkies28.K28Z041.datum049.translatedRoot
    Elkies28.K28Z041.datum047.exponent Elkies28.K28Z041.datum048.exponent Elkies28.K28Z041.datum049.exponent
    Elkies28.K28Z041.datum047.root Elkies28.K28Z041.datum048.root Elkies28.K28Z041.datum049.root
    88464 88465 88466
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum047 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum047 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum047 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum048 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum048 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum048 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum049 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum049 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum049 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88466, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148411) =
      [(88464, 2), (88465, 2), (88466, 2)])

/-- Fully split scalar CSR row 148412, above 1139911. -/
theorem row_148412 : ordinaryPi (FullData.A.row (148412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1139911) := ⟨Elkies28.K28Z041.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148412 : Fin 149155) 1139911
    Elkies28.K28Z041.datum051.translatedRoot Elkies28.K28Z041.datum052.translatedRoot Elkies28.K28Z041.datum053.translatedRoot
    Elkies28.K28Z041.datum051.exponent Elkies28.K28Z041.datum052.exponent Elkies28.K28Z041.datum053.exponent
    Elkies28.K28Z041.datum051.root Elkies28.K28Z041.datum052.root Elkies28.K28Z041.datum053.root
    88468 88469 88470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum051 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum051 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum051 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum052 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum052 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum052 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum053 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum053 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum053 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148412) =
      [(88468, 2), (88469, 2), (88470, 2)])

/-- Fully split scalar CSR row 148413, above 1139921. -/
theorem row_148413 : ordinaryPi (FullData.A.row (148413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1139921) := ⟨Elkies28.K28Z041.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148413 : Fin 149155) 1139921
    Elkies28.K28Z041.datum055.translatedRoot Elkies28.K28Z041.datum056.translatedRoot Elkies28.K28Z041.datum057.translatedRoot
    Elkies28.K28Z041.datum055.exponent Elkies28.K28Z041.datum056.exponent Elkies28.K28Z041.datum057.exponent
    Elkies28.K28Z041.datum055.root Elkies28.K28Z041.datum056.root Elkies28.K28Z041.datum057.root
    88472 88473 88474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum055 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum055 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum055 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum056 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum056 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum056 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum057 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum057 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum057 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148413) =
      [(88472, 2), (88473, 2), (88474, 2)])

/-- Fully split scalar CSR row 148414, above 1140157. -/
theorem row_148414 : ordinaryPi (FullData.A.row (148414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1140157) := ⟨Elkies28.K28Z041.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148414 : Fin 149155) 1140157
    Elkies28.K28Z041.datum064.translatedRoot Elkies28.K28Z041.datum065.translatedRoot Elkies28.K28Z041.datum066.translatedRoot
    Elkies28.K28Z041.datum064.exponent Elkies28.K28Z041.datum065.exponent Elkies28.K28Z041.datum066.exponent
    Elkies28.K28Z041.datum064.root Elkies28.K28Z041.datum065.root Elkies28.K28Z041.datum066.root
    88481 88482 88483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum064 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum064 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum064 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum065 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum065 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum065 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum066 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum066 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum066 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148414) =
      [(88481, 2), (88482, 2), (88483, 2)])

/-- Fully split scalar CSR row 148415, above 1140233. -/
theorem row_148415 : ordinaryPi (FullData.A.row (148415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1140233) := ⟨Elkies28.K28Z041.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148415 : Fin 149155) 1140233
    Elkies28.K28Z041.datum067.translatedRoot Elkies28.K28Z041.datum068.translatedRoot Elkies28.K28Z041.datum069.translatedRoot
    Elkies28.K28Z041.datum067.exponent Elkies28.K28Z041.datum068.exponent Elkies28.K28Z041.datum069.exponent
    Elkies28.K28Z041.datum067.root Elkies28.K28Z041.datum068.root Elkies28.K28Z041.datum069.root
    88484 88485 88486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum067 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum067 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum067 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum068 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum068 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum068 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum069 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum069 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum069 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148415) =
      [(88484, 2), (88485, 2), (88486, 2)])

/-- Fully split scalar CSR row 148416, above 1140353. -/
theorem row_148416 : ordinaryPi (FullData.A.row (148416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1140353) := ⟨Elkies28.K28Z041.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148416 : Fin 149155) 1140353
    Elkies28.K28Z041.datum074.translatedRoot Elkies28.K28Z041.datum075.translatedRoot Elkies28.K28Z041.datum076.translatedRoot
    Elkies28.K28Z041.datum074.exponent Elkies28.K28Z041.datum075.exponent Elkies28.K28Z041.datum076.exponent
    Elkies28.K28Z041.datum074.root Elkies28.K28Z041.datum075.root Elkies28.K28Z041.datum076.root
    88491 88492 88493
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum074 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum074 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum074 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum075 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum075 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum075 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum076 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum076 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum076 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88493, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148416) =
      [(88491, 2), (88492, 2), (88493, 2)])

/-- Fully split scalar CSR row 148417, above 1140431. -/
theorem row_148417 : ordinaryPi (FullData.A.row (148417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1140431) := ⟨Elkies28.K28Z041.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148417 : Fin 149155) 1140431
    Elkies28.K28Z041.datum079.translatedRoot Elkies28.K28Z041.datum080.translatedRoot Elkies28.K28Z041.datum081.translatedRoot
    Elkies28.K28Z041.datum079.exponent Elkies28.K28Z041.datum080.exponent Elkies28.K28Z041.datum081.exponent
    Elkies28.K28Z041.datum079.root Elkies28.K28Z041.datum080.root Elkies28.K28Z041.datum081.root
    88496 88497 88498
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum079 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum079 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum079 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum080 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum080 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum080 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum081 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum081 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum081 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88498, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148417) =
      [(88496, 2), (88497, 2), (88498, 2)])

/-- Fully split scalar CSR row 148418, above 1140619. -/
theorem row_148418 : ordinaryPi (FullData.A.row (148418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1140619) := ⟨Elkies28.K28Z041.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148418 : Fin 149155) 1140619
    Elkies28.K28Z041.datum092.translatedRoot Elkies28.K28Z041.datum093.translatedRoot Elkies28.K28Z041.datum094.translatedRoot
    Elkies28.K28Z041.datum092.exponent Elkies28.K28Z041.datum093.exponent Elkies28.K28Z041.datum094.exponent
    Elkies28.K28Z041.datum092.root Elkies28.K28Z041.datum093.root Elkies28.K28Z041.datum094.root
    88509 88510 88511
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum092 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum092 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum092 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum093 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum093 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum093 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum094 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum094 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum094 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88511, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148418) =
      [(88509, 2), (88510, 2), (88511, 2)])

/-- Fully split scalar CSR row 148419, above 1140677. -/
theorem row_148419 : ordinaryPi (FullData.A.row (148419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1140677) := ⟨Elkies28.K28Z041.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148419 : Fin 149155) 1140677
    Elkies28.K28Z041.datum096.translatedRoot Elkies28.K28Z041.datum097.translatedRoot Elkies28.K28Z041.datum098.translatedRoot
    Elkies28.K28Z041.datum096.exponent Elkies28.K28Z041.datum097.exponent Elkies28.K28Z041.datum098.exponent
    Elkies28.K28Z041.datum096.root Elkies28.K28Z041.datum097.root Elkies28.K28Z041.datum098.root
    88513 88514 88515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum096 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum096 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum096 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum097 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum097 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum097 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum098 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum098 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum098 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148419) =
      [(88513, 2), (88514, 2), (88515, 2)])

/-- Fully split scalar CSR row 148420, above 1140697. -/
theorem row_148420 : ordinaryPi (FullData.A.row (148420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1140697) := ⟨Elkies28.K28Z041.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148420 : Fin 149155) 1140697
    Elkies28.K28Z041.datum100.translatedRoot Elkies28.K28Z041.datum101.translatedRoot Elkies28.K28Z041.datum102.translatedRoot
    Elkies28.K28Z041.datum100.exponent Elkies28.K28Z041.datum101.exponent Elkies28.K28Z041.datum102.exponent
    Elkies28.K28Z041.datum100.root Elkies28.K28Z041.datum101.root Elkies28.K28Z041.datum102.root
    88517 88518 88519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum100 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum100 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum100 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum101 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum101 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum101 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum102 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum102 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum102 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148420) =
      [(88517, 2), (88518, 2), (88519, 2)])

/-- Fully split scalar CSR row 148421, above 1140847. -/
theorem row_148421 : ordinaryPi (FullData.A.row (148421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1140847) := ⟨Elkies28.K28Z041.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148421 : Fin 149155) 1140847
    Elkies28.K28Z041.datum107.translatedRoot Elkies28.K28Z041.datum108.translatedRoot Elkies28.K28Z041.datum109.translatedRoot
    Elkies28.K28Z041.datum107.exponent Elkies28.K28Z041.datum108.exponent Elkies28.K28Z041.datum109.exponent
    Elkies28.K28Z041.datum107.root Elkies28.K28Z041.datum108.root Elkies28.K28Z041.datum109.root
    88524 88525 88526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum107 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum107 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum107 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum108 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum108 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum108 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum109 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum109 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum109 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148421) =
      [(88524, 2), (88525, 2), (88526, 2)])

/-- Fully split scalar CSR row 148422, above 1140859. -/
theorem row_148422 : ordinaryPi (FullData.A.row (148422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1140859) := ⟨Elkies28.K28Z041.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148422 : Fin 149155) 1140859
    Elkies28.K28Z041.datum111.translatedRoot Elkies28.K28Z041.datum112.translatedRoot Elkies28.K28Z041.datum113.translatedRoot
    Elkies28.K28Z041.datum111.exponent Elkies28.K28Z041.datum112.exponent Elkies28.K28Z041.datum113.exponent
    Elkies28.K28Z041.datum111.root Elkies28.K28Z041.datum112.root Elkies28.K28Z041.datum113.root
    88528 88529 88530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum111 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum111 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum111 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum112 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum112 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum112 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum113 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum113 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum113 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148422) =
      [(88528, 2), (88529, 2), (88530, 2)])

/-- Fully split scalar CSR row 148423, above 1140959. -/
theorem row_148423 : ordinaryPi (FullData.A.row (148423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1140959) := ⟨Elkies28.K28Z041.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148423 : Fin 149155) 1140959
    Elkies28.K28Z041.datum119.translatedRoot Elkies28.K28Z041.datum120.translatedRoot Elkies28.K28Z041.datum121.translatedRoot
    Elkies28.K28Z041.datum119.exponent Elkies28.K28Z041.datum120.exponent Elkies28.K28Z041.datum121.exponent
    Elkies28.K28Z041.datum119.root Elkies28.K28Z041.datum120.root Elkies28.K28Z041.datum121.root
    88536 88537 88538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum119 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum119 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum119 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum120 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum120 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum120 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum121 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum121 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum121 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148423) =
      [(88536, 2), (88537, 2), (88538, 2)])

/-- Fully split scalar CSR row 148424, above 1141013. -/
theorem row_148424 : ordinaryPi (FullData.A.row (148424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1141013) := ⟨Elkies28.K28Z041.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148424 : Fin 149155) 1141013
    Elkies28.K28Z041.datum124.translatedRoot Elkies28.K28Z041.datum125.translatedRoot Elkies28.K28Z041.datum126.translatedRoot
    Elkies28.K28Z041.datum124.exponent Elkies28.K28Z041.datum125.exponent Elkies28.K28Z041.datum126.exponent
    Elkies28.K28Z041.datum124.root Elkies28.K28Z041.datum125.root Elkies28.K28Z041.datum126.root
    88541 88542 88543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum124 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum124 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum124 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum125 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum125 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum125 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum126 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum126 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum126 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148424) =
      [(88541, 2), (88542, 2), (88543, 2)])

/-- Fully split scalar CSR row 148425, above 1141303. -/
theorem row_148425 : ordinaryPi (FullData.A.row (148425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1141303) := ⟨Elkies28.K28Z041.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148425 : Fin 149155) 1141303
    Elkies28.K28Z041.datum139.translatedRoot Elkies28.K28Z041.datum140.translatedRoot Elkies28.K28Z041.datum141.translatedRoot
    Elkies28.K28Z041.datum139.exponent Elkies28.K28Z041.datum140.exponent Elkies28.K28Z041.datum141.exponent
    Elkies28.K28Z041.datum139.root Elkies28.K28Z041.datum140.root Elkies28.K28Z041.datum141.root
    88556 88557 88558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum139 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum139 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum139 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum140 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum140 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum140 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum141 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum141 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum141 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148425) =
      [(88556, 2), (88557, 2), (88558, 2)])

/-- Fully split scalar CSR row 148426, above 1141423. -/
theorem row_148426 : ordinaryPi (FullData.A.row (148426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1141423) := ⟨Elkies28.K28Z041.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148426 : Fin 149155) 1141423
    Elkies28.K28Z041.datum147.translatedRoot Elkies28.K28Z041.datum148.translatedRoot Elkies28.K28Z041.datum149.translatedRoot
    Elkies28.K28Z041.datum147.exponent Elkies28.K28Z041.datum148.exponent Elkies28.K28Z041.datum149.exponent
    Elkies28.K28Z041.datum147.root Elkies28.K28Z041.datum148.root Elkies28.K28Z041.datum149.root
    88564 88565 88566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum147 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum147 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum147 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum148 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum148 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum148 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum149 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum149 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum149 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148426) =
      [(88564, 2), (88565, 2), (88566, 2)])

/-- Fully split scalar CSR row 148427, above 1141477. -/
theorem row_148427 : ordinaryPi (FullData.A.row (148427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1141477) := ⟨Elkies28.K28Z041.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148427 : Fin 149155) 1141477
    Elkies28.K28Z041.datum152.translatedRoot Elkies28.K28Z041.datum153.translatedRoot Elkies28.K28Z041.datum154.translatedRoot
    Elkies28.K28Z041.datum152.exponent Elkies28.K28Z041.datum153.exponent Elkies28.K28Z041.datum154.exponent
    Elkies28.K28Z041.datum152.root Elkies28.K28Z041.datum153.root Elkies28.K28Z041.datum154.root
    88569 88570 88571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum152 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum152 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum152 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum153 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum153 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum153 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum154 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum154 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum154 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148427) =
      [(88569, 2), (88570, 2), (88571, 2)])

/-- Fully split scalar CSR row 148428, above 1141571. -/
theorem row_148428 : ordinaryPi (FullData.A.row (148428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1141571) := ⟨Elkies28.K28Z041.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148428 : Fin 149155) 1141571
    Elkies28.K28Z041.datum157.translatedRoot Elkies28.K28Z041.datum158.translatedRoot Elkies28.K28Z041.datum159.translatedRoot
    Elkies28.K28Z041.datum157.exponent Elkies28.K28Z041.datum158.exponent Elkies28.K28Z041.datum159.exponent
    Elkies28.K28Z041.datum157.root Elkies28.K28Z041.datum158.root Elkies28.K28Z041.datum159.root
    88574 88575 88576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum157 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum157 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum157 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum158 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum158 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum158 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum159 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum159 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum159 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148428) =
      [(88574, 2), (88575, 2), (88576, 2)])

/-- Fully split scalar CSR row 148429, above 1141597. -/
theorem row_148429 : ordinaryPi (FullData.A.row (148429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1141597) := ⟨Elkies28.K28Z041.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148429 : Fin 149155) 1141597
    Elkies28.K28Z041.datum160.translatedRoot Elkies28.K28Z041.datum161.translatedRoot Elkies28.K28Z041.datum162.translatedRoot
    Elkies28.K28Z041.datum160.exponent Elkies28.K28Z041.datum161.exponent Elkies28.K28Z041.datum162.exponent
    Elkies28.K28Z041.datum160.root Elkies28.K28Z041.datum161.root Elkies28.K28Z041.datum162.root
    88577 88578 88579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum160 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum160 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum160 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum161 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum161 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum161 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum162 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum162 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum162 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148429) =
      [(88577, 2), (88578, 2), (88579, 2)])

/-- Fully split scalar CSR row 148430, above 1141633. -/
theorem row_148430 : ordinaryPi (FullData.A.row (148430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1141633) := ⟨Elkies28.K28Z041.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148430 : Fin 149155) 1141633
    Elkies28.K28Z041.datum164.translatedRoot Elkies28.K28Z041.datum165.translatedRoot Elkies28.K28Z041.datum166.translatedRoot
    Elkies28.K28Z041.datum164.exponent Elkies28.K28Z041.datum165.exponent Elkies28.K28Z041.datum166.exponent
    Elkies28.K28Z041.datum164.root Elkies28.K28Z041.datum165.root Elkies28.K28Z041.datum166.root
    88581 88582 88583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum164 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum164 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum164 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum165 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum165 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum165 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum166 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum166 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum166 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148430) =
      [(88581, 2), (88582, 2), (88583, 2)])

/-- Fully split scalar CSR row 148431, above 1141667. -/
theorem row_148431 : ordinaryPi (FullData.A.row (148431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1141667) := ⟨Elkies28.K28Z041.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148431 : Fin 149155) 1141667
    Elkies28.K28Z041.datum169.translatedRoot Elkies28.K28Z041.datum170.translatedRoot Elkies28.K28Z041.datum171.translatedRoot
    Elkies28.K28Z041.datum169.exponent Elkies28.K28Z041.datum170.exponent Elkies28.K28Z041.datum171.exponent
    Elkies28.K28Z041.datum169.root Elkies28.K28Z041.datum170.root Elkies28.K28Z041.datum171.root
    88586 88587 88588
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum169 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum169 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum169 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum170 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum170 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum170 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum171 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum171 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum171 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88588, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148431) =
      [(88586, 2), (88587, 2), (88588, 2)])

/-- Fully split scalar CSR row 148432, above 1141717. -/
theorem row_148432 : ordinaryPi (FullData.A.row (148432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1141717) := ⟨Elkies28.K28Z041.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148432 : Fin 149155) 1141717
    Elkies28.K28Z041.datum172.translatedRoot Elkies28.K28Z041.datum173.translatedRoot Elkies28.K28Z041.datum174.translatedRoot
    Elkies28.K28Z041.datum172.exponent Elkies28.K28Z041.datum173.exponent Elkies28.K28Z041.datum174.exponent
    Elkies28.K28Z041.datum172.root Elkies28.K28Z041.datum173.root Elkies28.K28Z041.datum174.root
    88589 88590 88591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum172 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum172 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum172 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum173 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum173 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum173 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum174 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum174 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum174 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148432) =
      [(88589, 2), (88590, 2), (88591, 2)])

/-- Fully split scalar CSR row 148433, above 1141813. -/
theorem row_148433 : ordinaryPi (FullData.A.row (148433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1141813) := ⟨Elkies28.K28Z041.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148433 : Fin 149155) 1141813
    Elkies28.K28Z041.datum175.translatedRoot Elkies28.K28Z041.datum176.translatedRoot Elkies28.K28Z041.datum177.translatedRoot
    Elkies28.K28Z041.datum175.exponent Elkies28.K28Z041.datum176.exponent Elkies28.K28Z041.datum177.exponent
    Elkies28.K28Z041.datum175.root Elkies28.K28Z041.datum176.root Elkies28.K28Z041.datum177.root
    88592 88593 88594
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum175 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum175 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum175 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum176 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum176 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum176 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum177 ∈ Elkies28.K28C442.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum177 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum177 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88594, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148433) =
      [(88592, 2), (88593, 2), (88594, 2)])

/-- Fully split scalar CSR row 148434, above 1142017. -/
theorem row_148434 : ordinaryPi (FullData.A.row (148434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1142017) := ⟨Elkies28.K28Z041.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148434 : Fin 149155) 1142017
    Elkies28.K28Z041.datum187.translatedRoot Elkies28.K28Z041.datum188.translatedRoot Elkies28.K28Z041.datum189.translatedRoot
    Elkies28.K28Z041.datum187.exponent Elkies28.K28Z041.datum188.exponent Elkies28.K28Z041.datum189.exponent
    Elkies28.K28Z041.datum187.root Elkies28.K28Z041.datum188.root Elkies28.K28Z041.datum189.root
    88604 88605 88606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum187 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum187 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum187 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum188 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum188 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum188 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum189 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum189 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum189 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148434) =
      [(88604, 2), (88605, 2), (88606, 2)])

/-- Fully split scalar CSR row 148435, above 1142287. -/
theorem row_148435 : ordinaryPi (FullData.A.row (148435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1142287) := ⟨Elkies28.K28Z041.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148435 : Fin 149155) 1142287
    Elkies28.K28Z041.datum199.translatedRoot Elkies28.K28Z041.datum200.translatedRoot Elkies28.K28Z041.datum201.translatedRoot
    Elkies28.K28Z041.datum199.exponent Elkies28.K28Z041.datum200.exponent Elkies28.K28Z041.datum201.exponent
    Elkies28.K28Z041.datum199.root Elkies28.K28Z041.datum200.root Elkies28.K28Z041.datum201.root
    88616 88617 88618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum199 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum199 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum199 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum200 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum200 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum200 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum201 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum201 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum201 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148435) =
      [(88616, 2), (88617, 2), (88618, 2)])

/-- Fully split scalar CSR row 148436, above 1142321. -/
theorem row_148436 : ordinaryPi (FullData.A.row (148436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1142321) := ⟨Elkies28.K28Z041.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148436 : Fin 149155) 1142321
    Elkies28.K28Z041.datum203.translatedRoot Elkies28.K28Z041.datum204.translatedRoot Elkies28.K28Z041.datum205.translatedRoot
    Elkies28.K28Z041.datum203.exponent Elkies28.K28Z041.datum204.exponent Elkies28.K28Z041.datum205.exponent
    Elkies28.K28Z041.datum203.root Elkies28.K28Z041.datum204.root Elkies28.K28Z041.datum205.root
    88620 88621 88622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum203 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum203 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum203 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum204 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum204 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum204 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum205 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum205 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum205 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148436) =
      [(88620, 2), (88621, 2), (88622, 2)])

/-- Fully split scalar CSR row 148437, above 1142389. -/
theorem row_148437 : ordinaryPi (FullData.A.row (148437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1142389) := ⟨Elkies28.K28Z041.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148437 : Fin 149155) 1142389
    Elkies28.K28Z041.datum210.translatedRoot Elkies28.K28Z041.datum211.translatedRoot Elkies28.K28Z041.datum212.translatedRoot
    Elkies28.K28Z041.datum210.exponent Elkies28.K28Z041.datum211.exponent Elkies28.K28Z041.datum212.exponent
    Elkies28.K28Z041.datum210.root Elkies28.K28Z041.datum211.root Elkies28.K28Z041.datum212.root
    88627 88628 88629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum210 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum210 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum210 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum211 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum211 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum211 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum212 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum212 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum212 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148437) =
      [(88627, 2), (88628, 2), (88629, 2)])

/-- Fully split scalar CSR row 148438, above 1142509. -/
theorem row_148438 : ordinaryPi (FullData.A.row (148438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1142509) := ⟨Elkies28.K28Z041.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148438 : Fin 149155) 1142509
    Elkies28.K28Z041.datum217.translatedRoot Elkies28.K28Z041.datum218.translatedRoot Elkies28.K28Z041.datum219.translatedRoot
    Elkies28.K28Z041.datum217.exponent Elkies28.K28Z041.datum218.exponent Elkies28.K28Z041.datum219.exponent
    Elkies28.K28Z041.datum217.root Elkies28.K28Z041.datum218.root Elkies28.K28Z041.datum219.root
    88634 88635 88636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum217 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum217 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum217 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum218 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum218 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum218 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum219 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum219 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum219 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148438) =
      [(88634, 2), (88635, 2), (88636, 2)])

/-- Fully split scalar CSR row 148439, above 1142809. -/
theorem row_148439 : ordinaryPi (FullData.A.row (148439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1142809) := ⟨Elkies28.K28Z041.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148439 : Fin 149155) 1142809
    Elkies28.K28Z041.datum228.translatedRoot Elkies28.K28Z041.datum229.translatedRoot Elkies28.K28Z041.datum230.translatedRoot
    Elkies28.K28Z041.datum228.exponent Elkies28.K28Z041.datum229.exponent Elkies28.K28Z041.datum230.exponent
    Elkies28.K28Z041.datum228.root Elkies28.K28Z041.datum229.root Elkies28.K28Z041.datum230.root
    88645 88646 88647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum228 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum228 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum228 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum229 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum229 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum229 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum230 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum230 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum230 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148439) =
      [(88645, 2), (88646, 2), (88647, 2)])

/-- Fully split scalar CSR row 148440, above 1143019. -/
theorem row_148440 : ordinaryPi (FullData.A.row (148440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143019) := ⟨Elkies28.K28Z041.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148440 : Fin 149155) 1143019
    Elkies28.K28Z041.datum242.translatedRoot Elkies28.K28Z041.datum243.translatedRoot Elkies28.K28Z041.datum244.translatedRoot
    Elkies28.K28Z041.datum242.exponent Elkies28.K28Z041.datum243.exponent Elkies28.K28Z041.datum244.exponent
    Elkies28.K28Z041.datum242.root Elkies28.K28Z041.datum243.root Elkies28.K28Z041.datum244.root
    88659 88660 88661
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum242 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum242 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum242 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum243 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum243 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum243 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum244 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum244 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum244 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88661, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148440) =
      [(88659, 2), (88660, 2), (88661, 2)])

/-- Fully split scalar CSR row 148441, above 1143049. -/
theorem row_148441 : ordinaryPi (FullData.A.row (148441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143049) := ⟨Elkies28.K28Z041.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148441 : Fin 149155) 1143049
    Elkies28.K28Z041.datum246.translatedRoot Elkies28.K28Z041.datum247.translatedRoot Elkies28.K28Z041.datum248.translatedRoot
    Elkies28.K28Z041.datum246.exponent Elkies28.K28Z041.datum247.exponent Elkies28.K28Z041.datum248.exponent
    Elkies28.K28Z041.datum246.root Elkies28.K28Z041.datum247.root Elkies28.K28Z041.datum248.root
    88663 88664 88665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum246 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum246 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum246 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum247 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum247 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum247 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum248 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum248 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum248 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148441) =
      [(88663, 2), (88664, 2), (88665, 2)])

/-- Fully split scalar CSR row 148442, above 1143053. -/
theorem row_148442 : ordinaryPi (FullData.A.row (148442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143053) := ⟨Elkies28.K28Z041.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148442 : Fin 149155) 1143053
    Elkies28.K28Z041.datum249.translatedRoot Elkies28.K28Z041.datum250.translatedRoot Elkies28.K28Z041.datum251.translatedRoot
    Elkies28.K28Z041.datum249.exponent Elkies28.K28Z041.datum250.exponent Elkies28.K28Z041.datum251.exponent
    Elkies28.K28Z041.datum249.root Elkies28.K28Z041.datum250.root Elkies28.K28Z041.datum251.root
    88666 88667 88668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum249 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum249 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum249 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum250 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum250 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum250 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum251 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum251 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum251 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148442) =
      [(88666, 2), (88667, 2), (88668, 2)])

/-- Fully split scalar CSR row 148443, above 1143071. -/
theorem row_148443 : ordinaryPi (FullData.A.row (148443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143071) := ⟨Elkies28.K28Z041.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148443 : Fin 149155) 1143071
    Elkies28.K28Z041.datum254.translatedRoot Elkies28.K28Z041.datum255.translatedRoot Elkies28.K28Z041.datum256.translatedRoot
    Elkies28.K28Z041.datum254.exponent Elkies28.K28Z041.datum255.exponent Elkies28.K28Z041.datum256.exponent
    Elkies28.K28Z041.datum254.root Elkies28.K28Z041.datum255.root Elkies28.K28Z041.datum256.root
    88671 88672 88673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum254 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum254 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum254 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum255 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum255 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum255 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum256 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum256 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum256 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148443) =
      [(88671, 2), (88672, 2), (88673, 2)])

/-- Fully split scalar CSR row 148444, above 1143113. -/
theorem row_148444 : ordinaryPi (FullData.A.row (148444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143113) := ⟨Elkies28.K28Z041.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148444 : Fin 149155) 1143113
    Elkies28.K28Z041.datum258.translatedRoot Elkies28.K28Z041.datum259.translatedRoot Elkies28.K28Z041.datum260.translatedRoot
    Elkies28.K28Z041.datum258.exponent Elkies28.K28Z041.datum259.exponent Elkies28.K28Z041.datum260.exponent
    Elkies28.K28Z041.datum258.root Elkies28.K28Z041.datum259.root Elkies28.K28Z041.datum260.root
    88675 88676 88677
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum258 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum258 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum258 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum259 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum259 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum259 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum260 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum260 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum260 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88677, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148444) =
      [(88675, 2), (88676, 2), (88677, 2)])

/-- Fully split scalar CSR row 148445, above 1143269. -/
theorem row_148445 : ordinaryPi (FullData.A.row (148445 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143269) := ⟨Elkies28.K28Z041.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148445 : Fin 149155) 1143269
    Elkies28.K28Z041.datum266.translatedRoot Elkies28.K28Z041.datum267.translatedRoot Elkies28.K28Z041.datum268.translatedRoot
    Elkies28.K28Z041.datum266.exponent Elkies28.K28Z041.datum267.exponent Elkies28.K28Z041.datum268.exponent
    Elkies28.K28Z041.datum266.root Elkies28.K28Z041.datum267.root Elkies28.K28Z041.datum268.root
    88683 88684 88685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum266 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum266 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum266 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum267 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum267 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum267 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum268 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum268 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum268 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148445) =
      [(88683, 2), (88684, 2), (88685, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
