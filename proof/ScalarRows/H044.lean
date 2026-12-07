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
/-- Fully split scalar CSR row 138046, above 304541. -/
theorem row_138046 : ordinaryPi (FullData.A.row (138046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 304541) := ⟨Elkies28.K28Q022.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138046 : Fin 149155) 304541
    Elkies28.K28Q022.datum145.translatedRoot Elkies28.K28Q022.datum146.translatedRoot Elkies28.K28Q022.datum147.translatedRoot
    Elkies28.K28Q022.datum145.exponent Elkies28.K28Q022.datum146.exponent Elkies28.K28Q022.datum147.exponent
    Elkies28.K28Q022.datum145.root Elkies28.K28Q022.datum146.root Elkies28.K28Q022.datum147.root
    26362 26363 26364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum145 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum145 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum146 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum146 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum147 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum147 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138046) =
      [(26362, 2), (26363, 2), (26364, 2)])

/-- Fully split scalar CSR row 138047, above 304651. -/
theorem row_138047 : ordinaryPi (FullData.A.row (138047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 304651) := ⟨Elkies28.K28Q022.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138047 : Fin 149155) 304651
    Elkies28.K28Q022.datum152.translatedRoot Elkies28.K28Q022.datum153.translatedRoot Elkies28.K28Q022.datum154.translatedRoot
    Elkies28.K28Q022.datum152.exponent Elkies28.K28Q022.datum153.exponent Elkies28.K28Q022.datum154.exponent
    Elkies28.K28Q022.datum152.root Elkies28.K28Q022.datum153.root Elkies28.K28Q022.datum154.root
    26369 26370 26371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum152 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum152 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum152 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum153 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum153 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum153 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum154 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum154 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138047) =
      [(26369, 2), (26370, 2), (26371, 2)])

/-- Fully split scalar CSR row 138048, above 304663. -/
theorem row_138048 : ordinaryPi (FullData.A.row (138048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 304663) := ⟨Elkies28.K28Q022.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138048 : Fin 149155) 304663
    Elkies28.K28Q022.datum155.translatedRoot Elkies28.K28Q022.datum156.translatedRoot Elkies28.K28Q022.datum157.translatedRoot
    Elkies28.K28Q022.datum155.exponent Elkies28.K28Q022.datum156.exponent Elkies28.K28Q022.datum157.exponent
    Elkies28.K28Q022.datum155.root Elkies28.K28Q022.datum156.root Elkies28.K28Q022.datum157.root
    26372 26373 26374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum155 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum155 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum156 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum156 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum157 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum157 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum157 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138048) =
      [(26372, 2), (26373, 2), (26374, 2)])

/-- Fully split scalar CSR row 138049, above 304781. -/
theorem row_138049 : ordinaryPi (FullData.A.row (138049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 304781) := ⟨Elkies28.K28Q022.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138049 : Fin 149155) 304781
    Elkies28.K28Q022.datum165.translatedRoot Elkies28.K28Q022.datum166.translatedRoot Elkies28.K28Q022.datum167.translatedRoot
    Elkies28.K28Q022.datum165.exponent Elkies28.K28Q022.datum166.exponent Elkies28.K28Q022.datum167.exponent
    Elkies28.K28Q022.datum165.root Elkies28.K28Q022.datum166.root Elkies28.K28Q022.datum167.root
    26382 26383 26384
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum165 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum165 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum166 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum166 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum167 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum167 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26384, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138049) =
      [(26382, 2), (26383, 2), (26384, 2)])

/-- Fully split scalar CSR row 138050, above 304907. -/
theorem row_138050 : ordinaryPi (FullData.A.row (138050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 304907) := ⟨Elkies28.K28Q022.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138050 : Fin 149155) 304907
    Elkies28.K28Q022.datum171.translatedRoot Elkies28.K28Q022.datum172.translatedRoot Elkies28.K28Q022.datum173.translatedRoot
    Elkies28.K28Q022.datum171.exponent Elkies28.K28Q022.datum172.exponent Elkies28.K28Q022.datum173.exponent
    Elkies28.K28Q022.datum171.root Elkies28.K28Q022.datum172.root Elkies28.K28Q022.datum173.root
    26388 26389 26390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum171 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum171 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum171 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum172 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum172 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum172 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum173 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum173 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138050) =
      [(26388, 2), (26389, 2), (26390, 2)])

/-- Fully split scalar CSR row 138051, above 304943. -/
theorem row_138051 : ordinaryPi (FullData.A.row (138051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 304943) := ⟨Elkies28.K28Q022.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138051 : Fin 149155) 304943
    Elkies28.K28Q022.datum176.translatedRoot Elkies28.K28Q022.datum177.translatedRoot Elkies28.K28Q022.datum178.translatedRoot
    Elkies28.K28Q022.datum176.exponent Elkies28.K28Q022.datum177.exponent Elkies28.K28Q022.datum178.exponent
    Elkies28.K28Q022.datum176.root Elkies28.K28Q022.datum177.root Elkies28.K28Q022.datum178.root
    26393 26394 26395
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum176 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum176 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum177 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum177 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum177 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum178 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum178 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26395, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138051) =
      [(26393, 2), (26394, 2), (26395, 2)])

/-- Fully split scalar CSR row 138052, above 304961. -/
theorem row_138052 : ordinaryPi (FullData.A.row (138052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 304961) := ⟨Elkies28.K28Q022.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138052 : Fin 149155) 304961
    Elkies28.K28Q022.datum180.translatedRoot Elkies28.K28Q022.datum181.translatedRoot Elkies28.K28Q022.datum182.translatedRoot
    Elkies28.K28Q022.datum180.exponent Elkies28.K28Q022.datum181.exponent Elkies28.K28Q022.datum182.exponent
    Elkies28.K28Q022.datum180.root Elkies28.K28Q022.datum181.root Elkies28.K28Q022.datum182.root
    26397 26398 26399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum180 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum180 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum181 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum181 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum182 ∈ Elkies28.K28C131.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum182 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138052) =
      [(26397, 2), (26398, 2), (26399, 2)])

/-- Fully split scalar CSR row 138053, above 305017. -/
theorem row_138053 : ordinaryPi (FullData.A.row (138053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305017) := ⟨Elkies28.K28Q022.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138053 : Fin 149155) 305017
    Elkies28.K28Q022.datum185.translatedRoot Elkies28.K28Q022.datum186.translatedRoot Elkies28.K28Q022.datum187.translatedRoot
    Elkies28.K28Q022.datum185.exponent Elkies28.K28Q022.datum186.exponent Elkies28.K28Q022.datum187.exponent
    Elkies28.K28Q022.datum185.root Elkies28.K28Q022.datum186.root Elkies28.K28Q022.datum187.root
    26402 26403 26404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum185 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum185 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum185 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum186 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum186 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum186 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum187 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum187 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum187 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138053) =
      [(26402, 2), (26403, 2), (26404, 2)])

/-- Fully split scalar CSR row 138054, above 305069. -/
theorem row_138054 : ordinaryPi (FullData.A.row (138054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305069) := ⟨Elkies28.K28Q022.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138054 : Fin 149155) 305069
    Elkies28.K28Q022.datum189.translatedRoot Elkies28.K28Q022.datum190.translatedRoot Elkies28.K28Q022.datum191.translatedRoot
    Elkies28.K28Q022.datum189.exponent Elkies28.K28Q022.datum190.exponent Elkies28.K28Q022.datum191.exponent
    Elkies28.K28Q022.datum189.root Elkies28.K28Q022.datum190.root Elkies28.K28Q022.datum191.root
    26406 26407 26408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum189 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum189 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum190 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum190 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum191 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum191 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138054) =
      [(26406, 2), (26407, 2), (26408, 2)])

/-- Fully split scalar CSR row 138055, above 305101. -/
theorem row_138055 : ordinaryPi (FullData.A.row (138055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305101) := ⟨Elkies28.K28Q022.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138055 : Fin 149155) 305101
    Elkies28.K28Q022.datum192.translatedRoot Elkies28.K28Q022.datum193.translatedRoot Elkies28.K28Q022.datum194.translatedRoot
    Elkies28.K28Q022.datum192.exponent Elkies28.K28Q022.datum193.exponent Elkies28.K28Q022.datum194.exponent
    Elkies28.K28Q022.datum192.root Elkies28.K28Q022.datum193.root Elkies28.K28Q022.datum194.root
    26409 26410 26411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum192 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum192 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum193 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum193 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum194 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum194 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138055) =
      [(26409, 2), (26410, 2), (26411, 2)])

/-- Fully split scalar CSR row 138056, above 305147. -/
theorem row_138056 : ordinaryPi (FullData.A.row (138056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305147) := ⟨Elkies28.K28Q022.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138056 : Fin 149155) 305147
    Elkies28.K28Q022.datum199.translatedRoot Elkies28.K28Q022.datum200.translatedRoot Elkies28.K28Q022.datum201.translatedRoot
    Elkies28.K28Q022.datum199.exponent Elkies28.K28Q022.datum200.exponent Elkies28.K28Q022.datum201.exponent
    Elkies28.K28Q022.datum199.root Elkies28.K28Q022.datum200.root Elkies28.K28Q022.datum201.root
    26416 26417 26418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum199 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum199 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum200 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum200 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum201 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum201 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138056) =
      [(26416, 2), (26417, 2), (26418, 2)])

/-- Fully split scalar CSR row 138057, above 305329. -/
theorem row_138057 : ordinaryPi (FullData.A.row (138057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305329) := ⟨Elkies28.K28Q022.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138057 : Fin 149155) 305329
    Elkies28.K28Q022.datum208.translatedRoot Elkies28.K28Q022.datum209.translatedRoot Elkies28.K28Q022.datum210.translatedRoot
    Elkies28.K28Q022.datum208.exponent Elkies28.K28Q022.datum209.exponent Elkies28.K28Q022.datum210.exponent
    Elkies28.K28Q022.datum208.root Elkies28.K28Q022.datum209.root Elkies28.K28Q022.datum210.root
    26425 26426 26427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum208 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum208 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum209 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum209 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum210 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum210 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138057) =
      [(26425, 2), (26426, 2), (26427, 2)])

/-- Fully split scalar CSR row 138058, above 305353. -/
theorem row_138058 : ordinaryPi (FullData.A.row (138058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305353) := ⟨Elkies28.K28Q022.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138058 : Fin 149155) 305353
    Elkies28.K28Q022.datum212.translatedRoot Elkies28.K28Q022.datum213.translatedRoot Elkies28.K28Q022.datum214.translatedRoot
    Elkies28.K28Q022.datum212.exponent Elkies28.K28Q022.datum213.exponent Elkies28.K28Q022.datum214.exponent
    Elkies28.K28Q022.datum212.root Elkies28.K28Q022.datum213.root Elkies28.K28Q022.datum214.root
    26429 26430 26431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum212 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum212 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum213 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum213 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum214 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum214 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138058) =
      [(26429, 2), (26430, 2), (26431, 2)])

/-- Fully split scalar CSR row 138059, above 305363. -/
theorem row_138059 : ordinaryPi (FullData.A.row (138059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305363) := ⟨Elkies28.K28Q022.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138059 : Fin 149155) 305363
    Elkies28.K28Q022.datum215.translatedRoot Elkies28.K28Q022.datum216.translatedRoot Elkies28.K28Q022.datum217.translatedRoot
    Elkies28.K28Q022.datum215.exponent Elkies28.K28Q022.datum216.exponent Elkies28.K28Q022.datum217.exponent
    Elkies28.K28Q022.datum215.root Elkies28.K28Q022.datum216.root Elkies28.K28Q022.datum217.root
    26432 26433 26434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum215 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum215 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum216 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum216 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum217 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum217 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138059) =
      [(26432, 2), (26433, 2), (26434, 2)])

/-- Fully split scalar CSR row 138060, above 305411. -/
theorem row_138060 : ordinaryPi (FullData.A.row (138060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305411) := ⟨Elkies28.K28Q022.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138060 : Fin 149155) 305411
    Elkies28.K28Q022.datum219.translatedRoot Elkies28.K28Q022.datum220.translatedRoot Elkies28.K28Q022.datum221.translatedRoot
    Elkies28.K28Q022.datum219.exponent Elkies28.K28Q022.datum220.exponent Elkies28.K28Q022.datum221.exponent
    Elkies28.K28Q022.datum219.root Elkies28.K28Q022.datum220.root Elkies28.K28Q022.datum221.root
    26436 26437 26438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum219 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum219 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum220 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum220 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum221 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum221 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138060) =
      [(26436, 2), (26437, 2), (26438, 2)])

/-- Fully split scalar CSR row 138061, above 305419. -/
theorem row_138061 : ordinaryPi (FullData.A.row (138061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305419) := ⟨Elkies28.K28Q022.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138061 : Fin 149155) 305419
    Elkies28.K28Q022.datum223.translatedRoot Elkies28.K28Q022.datum224.translatedRoot Elkies28.K28Q022.datum225.translatedRoot
    Elkies28.K28Q022.datum223.exponent Elkies28.K28Q022.datum224.exponent Elkies28.K28Q022.datum225.exponent
    Elkies28.K28Q022.datum223.root Elkies28.K28Q022.datum224.root Elkies28.K28Q022.datum225.root
    26440 26441 26442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum223 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum223 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum224 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum224 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum225 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum225 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138061) =
      [(26440, 2), (26441, 2), (26442, 2)])

/-- Fully split scalar CSR row 138062, above 305483. -/
theorem row_138062 : ordinaryPi (FullData.A.row (138062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305483) := ⟨Elkies28.K28Q022.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138062 : Fin 149155) 305483
    Elkies28.K28Q022.datum229.translatedRoot Elkies28.K28Q022.datum230.translatedRoot Elkies28.K28Q022.datum231.translatedRoot
    Elkies28.K28Q022.datum229.exponent Elkies28.K28Q022.datum230.exponent Elkies28.K28Q022.datum231.exponent
    Elkies28.K28Q022.datum229.root Elkies28.K28Q022.datum230.root Elkies28.K28Q022.datum231.root
    26446 26447 26448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum229 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum229 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum230 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum230 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum231 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum231 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum231 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138062) =
      [(26446, 2), (26447, 2), (26448, 2)])

/-- Fully split scalar CSR row 138063, above 305533. -/
theorem row_138063 : ordinaryPi (FullData.A.row (138063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305533) := ⟨Elkies28.K28Q022.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138063 : Fin 149155) 305533
    Elkies28.K28Q022.datum234.translatedRoot Elkies28.K28Q022.datum235.translatedRoot Elkies28.K28Q022.datum236.translatedRoot
    Elkies28.K28Q022.datum234.exponent Elkies28.K28Q022.datum235.exponent Elkies28.K28Q022.datum236.exponent
    Elkies28.K28Q022.datum234.root Elkies28.K28Q022.datum235.root Elkies28.K28Q022.datum236.root
    26451 26452 26453
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum234 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum234 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum235 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum235 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum236 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum236 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26453, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138063) =
      [(26451, 2), (26452, 2), (26453, 2)])

/-- Fully split scalar CSR row 138064, above 305749. -/
theorem row_138064 : ordinaryPi (FullData.A.row (138064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305749) := ⟨Elkies28.K28Q022.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138064 : Fin 149155) 305749
    Elkies28.K28Q022.datum244.translatedRoot Elkies28.K28Q022.datum245.translatedRoot Elkies28.K28Q022.datum246.translatedRoot
    Elkies28.K28Q022.datum244.exponent Elkies28.K28Q022.datum245.exponent Elkies28.K28Q022.datum246.exponent
    Elkies28.K28Q022.datum244.root Elkies28.K28Q022.datum245.root Elkies28.K28Q022.datum246.root
    26461 26462 26463
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum244 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum244 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum245 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum245 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum246 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum246 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26463, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138064) =
      [(26461, 2), (26462, 2), (26463, 2)])

/-- Fully split scalar CSR row 138065, above 305857. -/
theorem row_138065 : ordinaryPi (FullData.A.row (138065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 305857) := ⟨Elkies28.K28Q022.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138065 : Fin 149155) 305857
    Elkies28.K28Q022.datum249.translatedRoot Elkies28.K28Q022.datum250.translatedRoot Elkies28.K28Q022.datum251.translatedRoot
    Elkies28.K28Q022.datum249.exponent Elkies28.K28Q022.datum250.exponent Elkies28.K28Q022.datum251.exponent
    Elkies28.K28Q022.datum249.root Elkies28.K28Q022.datum250.root Elkies28.K28Q022.datum251.root
    26466 26467 26468
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum249 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum249 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum250 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum250 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum251 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum251 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26468, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138065) =
      [(26466, 2), (26467, 2), (26468, 2)])

/-- Fully split scalar CSR row 138066, above 306133. -/
theorem row_138066 : ordinaryPi (FullData.A.row (138066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 306133) := ⟨Elkies28.K28Q022.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138066 : Fin 149155) 306133
    Elkies28.K28Q022.datum258.translatedRoot Elkies28.K28Q022.datum259.translatedRoot Elkies28.K28Q022.datum260.translatedRoot
    Elkies28.K28Q022.datum258.exponent Elkies28.K28Q022.datum259.exponent Elkies28.K28Q022.datum260.exponent
    Elkies28.K28Q022.datum258.root Elkies28.K28Q022.datum259.root Elkies28.K28Q022.datum260.root
    26475 26476 26477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum258 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum258 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum259 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum259 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum260 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum260 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138066) =
      [(26475, 2), (26476, 2), (26477, 2)])

/-- Fully split scalar CSR row 138067, above 306191. -/
theorem row_138067 : ordinaryPi (FullData.A.row (138067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 306191) := ⟨Elkies28.K28Q022.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138067 : Fin 149155) 306191
    Elkies28.K28Q022.datum264.translatedRoot Elkies28.K28Q022.datum265.translatedRoot Elkies28.K28Q022.datum266.translatedRoot
    Elkies28.K28Q022.datum264.exponent Elkies28.K28Q022.datum265.exponent Elkies28.K28Q022.datum266.exponent
    Elkies28.K28Q022.datum264.root Elkies28.K28Q022.datum265.root Elkies28.K28Q022.datum266.root
    26481 26482 26483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum264 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum264 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum265 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum265 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum266 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum266 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138067) =
      [(26481, 2), (26482, 2), (26483, 2)])

/-- Fully split scalar CSR row 138068, above 306259. -/
theorem row_138068 : ordinaryPi (FullData.A.row (138068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 306259) := ⟨Elkies28.K28Q022.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138068 : Fin 149155) 306259
    Elkies28.K28Q022.datum271.translatedRoot Elkies28.K28Q022.datum272.translatedRoot Elkies28.K28Q022.datum273.translatedRoot
    Elkies28.K28Q022.datum271.exponent Elkies28.K28Q022.datum272.exponent Elkies28.K28Q022.datum273.exponent
    Elkies28.K28Q022.datum271.root Elkies28.K28Q022.datum272.root Elkies28.K28Q022.datum273.root
    26488 26489 26490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum271 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum271 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum272 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum272 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum273 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum273 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138068) =
      [(26488, 2), (26489, 2), (26490, 2)])

/-- Fully split scalar CSR row 138069, above 306419. -/
theorem row_138069 : ordinaryPi (FullData.A.row (138069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 306419) := ⟨Elkies28.K28Q022.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138069 : Fin 149155) 306419
    Elkies28.K28Q022.datum283.translatedRoot Elkies28.K28Q022.datum284.translatedRoot Elkies28.K28Q022.datum285.translatedRoot
    Elkies28.K28Q022.datum283.exponent Elkies28.K28Q022.datum284.exponent Elkies28.K28Q022.datum285.exponent
    Elkies28.K28Q022.datum283.root Elkies28.K28Q022.datum284.root Elkies28.K28Q022.datum285.root
    26500 26501 26502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum283 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum283 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum284 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum284 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum285 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum285 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum285 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138069) =
      [(26500, 2), (26501, 2), (26502, 2)])

/-- Fully split scalar CSR row 138070, above 306503. -/
theorem row_138070 : ordinaryPi (FullData.A.row (138070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 306503) := ⟨Elkies28.K28Q022.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138070 : Fin 149155) 306503
    Elkies28.K28Q022.datum289.translatedRoot Elkies28.K28Q022.datum290.translatedRoot Elkies28.K28Q022.datum291.translatedRoot
    Elkies28.K28Q022.datum289.exponent Elkies28.K28Q022.datum290.exponent Elkies28.K28Q022.datum291.exponent
    Elkies28.K28Q022.datum289.root Elkies28.K28Q022.datum290.root Elkies28.K28Q022.datum291.root
    26506 26507 26508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum289 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum289 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum289 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum290 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum290 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum290 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum291 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum291 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138070) =
      [(26506, 2), (26507, 2), (26508, 2)])

/-- Fully split scalar CSR row 138071, above 306763. -/
theorem row_138071 : ordinaryPi (FullData.A.row (138071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 306763) := ⟨Elkies28.K28Q022.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138071 : Fin 149155) 306763
    Elkies28.K28Q022.datum301.translatedRoot Elkies28.K28Q022.datum302.translatedRoot Elkies28.K28Q022.datum303.translatedRoot
    Elkies28.K28Q022.datum301.exponent Elkies28.K28Q022.datum302.exponent Elkies28.K28Q022.datum303.exponent
    Elkies28.K28Q022.datum301.root Elkies28.K28Q022.datum302.root Elkies28.K28Q022.datum303.root
    26518 26519 26520
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum301 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum301 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum302 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum302 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum302 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum303 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum303 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26520, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138071) =
      [(26518, 2), (26519, 2), (26520, 2)])

/-- Fully split scalar CSR row 138072, above 306847. -/
theorem row_138072 : ordinaryPi (FullData.A.row (138072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 306847) := ⟨Elkies28.K28Q022.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138072 : Fin 149155) 306847
    Elkies28.K28Q022.datum308.translatedRoot Elkies28.K28Q022.datum309.translatedRoot Elkies28.K28Q022.datum310.translatedRoot
    Elkies28.K28Q022.datum308.exponent Elkies28.K28Q022.datum309.exponent Elkies28.K28Q022.datum310.exponent
    Elkies28.K28Q022.datum308.root Elkies28.K28Q022.datum309.root Elkies28.K28Q022.datum310.root
    26525 26526 26527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum308 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum308 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum309 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum309 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum310 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum310 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138072) =
      [(26525, 2), (26526, 2), (26527, 2)])

/-- Fully split scalar CSR row 138073, above 306919. -/
theorem row_138073 : ordinaryPi (FullData.A.row (138073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 306919) := ⟨Elkies28.K28Q022.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138073 : Fin 149155) 306919
    Elkies28.K28Q022.datum317.translatedRoot Elkies28.K28Q022.datum318.translatedRoot Elkies28.K28Q022.datum319.translatedRoot
    Elkies28.K28Q022.datum317.exponent Elkies28.K28Q022.datum318.exponent Elkies28.K28Q022.datum319.exponent
    Elkies28.K28Q022.datum317.root Elkies28.K28Q022.datum318.root Elkies28.K28Q022.datum319.root
    26534 26535 26536
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum317 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum317 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum318 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum318 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum319 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum319 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26536, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138073) =
      [(26534, 2), (26535, 2), (26536, 2)])

/-- Fully split scalar CSR row 138074, above 306953. -/
theorem row_138074 : ordinaryPi (FullData.A.row (138074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 306953) := ⟨Elkies28.K28Q022.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138074 : Fin 149155) 306953
    Elkies28.K28Q022.datum323.translatedRoot Elkies28.K28Q022.datum324.translatedRoot Elkies28.K28Q022.datum325.translatedRoot
    Elkies28.K28Q022.datum323.exponent Elkies28.K28Q022.datum324.exponent Elkies28.K28Q022.datum325.exponent
    Elkies28.K28Q022.datum323.root Elkies28.K28Q022.datum324.root Elkies28.K28Q022.datum325.root
    26540 26541 26542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum323 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum323 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum324 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum324 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum325 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum325 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138074) =
      [(26540, 2), (26541, 2), (26542, 2)])

/-- Fully split scalar CSR row 138075, above 307033. -/
theorem row_138075 : ordinaryPi (FullData.A.row (138075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307033) := ⟨Elkies28.K28Q022.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138075 : Fin 149155) 307033
    Elkies28.K28Q022.datum329.translatedRoot Elkies28.K28Q022.datum330.translatedRoot Elkies28.K28Q022.datum331.translatedRoot
    Elkies28.K28Q022.datum329.exponent Elkies28.K28Q022.datum330.exponent Elkies28.K28Q022.datum331.exponent
    Elkies28.K28Q022.datum329.root Elkies28.K28Q022.datum330.root Elkies28.K28Q022.datum331.root
    26546 26547 26548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum329 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum329 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum330 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum330 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum331 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum331 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138075) =
      [(26546, 2), (26547, 2), (26548, 2)])

/-- Fully split scalar CSR row 138076, above 307067. -/
theorem row_138076 : ordinaryPi (FullData.A.row (138076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307067) := ⟨Elkies28.K28Q022.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138076 : Fin 149155) 307067
    Elkies28.K28Q022.datum332.translatedRoot Elkies28.K28Q022.datum333.translatedRoot Elkies28.K28Q022.datum334.translatedRoot
    Elkies28.K28Q022.datum332.exponent Elkies28.K28Q022.datum333.exponent Elkies28.K28Q022.datum334.exponent
    Elkies28.K28Q022.datum332.root Elkies28.K28Q022.datum333.root Elkies28.K28Q022.datum334.root
    26549 26550 26551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum332 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum332 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum333 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum333 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum334 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum334 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138076) =
      [(26549, 2), (26550, 2), (26551, 2)])

/-- Fully split scalar CSR row 138077, above 307091. -/
theorem row_138077 : ordinaryPi (FullData.A.row (138077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307091) := ⟨Elkies28.K28Q022.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138077 : Fin 149155) 307091
    Elkies28.K28Q022.datum335.translatedRoot Elkies28.K28Q022.datum336.translatedRoot Elkies28.K28Q022.datum337.translatedRoot
    Elkies28.K28Q022.datum335.exponent Elkies28.K28Q022.datum336.exponent Elkies28.K28Q022.datum337.exponent
    Elkies28.K28Q022.datum335.root Elkies28.K28Q022.datum336.root Elkies28.K28Q022.datum337.root
    26552 26553 26554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum335 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum335 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum336 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum336 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum337 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum337 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138077) =
      [(26552, 2), (26553, 2), (26554, 2)])

/-- Fully split scalar CSR row 138078, above 307093. -/
theorem row_138078 : ordinaryPi (FullData.A.row (138078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307093) := ⟨Elkies28.K28Q022.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138078 : Fin 149155) 307093
    Elkies28.K28Q022.datum338.translatedRoot Elkies28.K28Q022.datum339.translatedRoot Elkies28.K28Q022.datum340.translatedRoot
    Elkies28.K28Q022.datum338.exponent Elkies28.K28Q022.datum339.exponent Elkies28.K28Q022.datum340.exponent
    Elkies28.K28Q022.datum338.root Elkies28.K28Q022.datum339.root Elkies28.K28Q022.datum340.root
    26555 26556 26557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum338 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum338 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum339 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum339 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum340 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum340 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138078) =
      [(26555, 2), (26556, 2), (26557, 2)])

/-- Fully split scalar CSR row 138079, above 307121. -/
theorem row_138079 : ordinaryPi (FullData.A.row (138079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307121) := ⟨Elkies28.K28Q022.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138079 : Fin 149155) 307121
    Elkies28.K28Q022.datum341.translatedRoot Elkies28.K28Q022.datum342.translatedRoot Elkies28.K28Q022.datum343.translatedRoot
    Elkies28.K28Q022.datum341.exponent Elkies28.K28Q022.datum342.exponent Elkies28.K28Q022.datum343.exponent
    Elkies28.K28Q022.datum341.root Elkies28.K28Q022.datum342.root Elkies28.K28Q022.datum343.root
    26558 26559 26560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum341 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum341 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum342 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum342 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum343 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum343 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138079) =
      [(26558, 2), (26559, 2), (26560, 2)])

/-- Fully split scalar CSR row 138080, above 307129. -/
theorem row_138080 : ordinaryPi (FullData.A.row (138080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307129) := ⟨Elkies28.K28Q022.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138080 : Fin 149155) 307129
    Elkies28.K28Q022.datum344.translatedRoot Elkies28.K28Q022.datum345.translatedRoot Elkies28.K28Q022.datum346.translatedRoot
    Elkies28.K28Q022.datum344.exponent Elkies28.K28Q022.datum345.exponent Elkies28.K28Q022.datum346.exponent
    Elkies28.K28Q022.datum344.root Elkies28.K28Q022.datum345.root Elkies28.K28Q022.datum346.root
    26561 26562 26563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum344 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum344 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum345 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum345 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum346 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum346 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138080) =
      [(26561, 2), (26562, 2), (26563, 2)])

/-- Fully split scalar CSR row 138081, above 307187. -/
theorem row_138081 : ordinaryPi (FullData.A.row (138081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307187) := ⟨Elkies28.K28Q022.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138081 : Fin 149155) 307187
    Elkies28.K28Q022.datum350.translatedRoot Elkies28.K28Q022.datum351.translatedRoot Elkies28.K28Q022.datum352.translatedRoot
    Elkies28.K28Q022.datum350.exponent Elkies28.K28Q022.datum351.exponent Elkies28.K28Q022.datum352.exponent
    Elkies28.K28Q022.datum350.root Elkies28.K28Q022.datum351.root Elkies28.K28Q022.datum352.root
    26567 26568 26569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum350 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum350 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum351 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum351 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum352 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum352 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138081) =
      [(26567, 2), (26568, 2), (26569, 2)])

/-- Fully split scalar CSR row 138082, above 307367. -/
theorem row_138082 : ordinaryPi (FullData.A.row (138082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307367) := ⟨Elkies28.K28Q022.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138082 : Fin 149155) 307367
    Elkies28.K28Q022.datum362.translatedRoot Elkies28.K28Q022.datum363.translatedRoot Elkies28.K28Q022.datum364.translatedRoot
    Elkies28.K28Q022.datum362.exponent Elkies28.K28Q022.datum363.exponent Elkies28.K28Q022.datum364.exponent
    Elkies28.K28Q022.datum362.root Elkies28.K28Q022.datum363.root Elkies28.K28Q022.datum364.root
    26579 26580 26581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum362 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum362 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum362 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum363 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum363 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum364 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum364 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138082) =
      [(26579, 2), (26580, 2), (26581, 2)])

/-- Fully split scalar CSR row 138083, above 307537. -/
theorem row_138083 : ordinaryPi (FullData.A.row (138083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307537) := ⟨Elkies28.K28Q022.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138083 : Fin 149155) 307537
    Elkies28.K28Q022.datum373.translatedRoot Elkies28.K28Q022.datum374.translatedRoot Elkies28.K28Q022.datum375.translatedRoot
    Elkies28.K28Q022.datum373.exponent Elkies28.K28Q022.datum374.exponent Elkies28.K28Q022.datum375.exponent
    Elkies28.K28Q022.datum373.root Elkies28.K28Q022.datum374.root Elkies28.K28Q022.datum375.root
    26590 26591 26592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum373 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum373 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum374 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum374 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum375 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum375 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138083) =
      [(26590, 2), (26591, 2), (26592, 2)])

/-- Fully split scalar CSR row 138084, above 307589. -/
theorem row_138084 : ordinaryPi (FullData.A.row (138084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307589) := ⟨Elkies28.K28Q022.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138084 : Fin 149155) 307589
    Elkies28.K28Q022.datum378.translatedRoot Elkies28.K28Q022.datum379.translatedRoot Elkies28.K28Q022.datum380.translatedRoot
    Elkies28.K28Q022.datum378.exponent Elkies28.K28Q022.datum379.exponent Elkies28.K28Q022.datum380.exponent
    Elkies28.K28Q022.datum378.root Elkies28.K28Q022.datum379.root Elkies28.K28Q022.datum380.root
    26595 26596 26597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum378 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum378 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum379 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum379 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum380 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum380 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138084) =
      [(26595, 2), (26596, 2), (26597, 2)])

/-- Fully split scalar CSR row 138085, above 307633. -/
theorem row_138085 : ordinaryPi (FullData.A.row (138085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307633) := ⟨Elkies28.K28Q022.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138085 : Fin 149155) 307633
    Elkies28.K28Q022.datum381.translatedRoot Elkies28.K28Q022.datum382.translatedRoot Elkies28.K28Q022.datum383.translatedRoot
    Elkies28.K28Q022.datum381.exponent Elkies28.K28Q022.datum382.exponent Elkies28.K28Q022.datum383.exponent
    Elkies28.K28Q022.datum381.root Elkies28.K28Q022.datum382.root Elkies28.K28Q022.datum383.root
    26598 26599 26600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum381 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum381 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum382 ∈ Elkies28.K28C132.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum382 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum383 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum383 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138085) =
      [(26598, 2), (26599, 2), (26600, 2)])

/-- Fully split scalar CSR row 138086, above 307711. -/
theorem row_138086 : ordinaryPi (FullData.A.row (138086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307711) := ⟨Elkies28.K28Q022.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138086 : Fin 149155) 307711
    Elkies28.K28Q022.datum387.translatedRoot Elkies28.K28Q022.datum388.translatedRoot Elkies28.K28Q022.datum389.translatedRoot
    Elkies28.K28Q022.datum387.exponent Elkies28.K28Q022.datum388.exponent Elkies28.K28Q022.datum389.exponent
    Elkies28.K28Q022.datum387.root Elkies28.K28Q022.datum388.root Elkies28.K28Q022.datum389.root
    26604 26605 26606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum387 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum387 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum388 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum388 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum389 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum389 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138086) =
      [(26604, 2), (26605, 2), (26606, 2)])

/-- Fully split scalar CSR row 138087, above 307817. -/
theorem row_138087 : ordinaryPi (FullData.A.row (138087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307817) := ⟨Elkies28.K28Q022.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138087 : Fin 149155) 307817
    Elkies28.K28Q022.datum391.translatedRoot Elkies28.K28Q022.datum392.translatedRoot Elkies28.K28Q022.datum393.translatedRoot
    Elkies28.K28Q022.datum391.exponent Elkies28.K28Q022.datum392.exponent Elkies28.K28Q022.datum393.exponent
    Elkies28.K28Q022.datum391.root Elkies28.K28Q022.datum392.root Elkies28.K28Q022.datum393.root
    26608 26609 26610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum391 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum391 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum392 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum392 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum392 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum393 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum393 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138087) =
      [(26608, 2), (26609, 2), (26610, 2)])

/-- Fully split scalar CSR row 138088, above 307871. -/
theorem row_138088 : ordinaryPi (FullData.A.row (138088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307871) := ⟨Elkies28.K28Q022.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138088 : Fin 149155) 307871
    Elkies28.K28Q022.datum397.translatedRoot Elkies28.K28Q022.datum398.translatedRoot Elkies28.K28Q022.datum399.translatedRoot
    Elkies28.K28Q022.datum397.exponent Elkies28.K28Q022.datum398.exponent Elkies28.K28Q022.datum399.exponent
    Elkies28.K28Q022.datum397.root Elkies28.K28Q022.datum398.root Elkies28.K28Q022.datum399.root
    26614 26615 26616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum397 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum397 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum398 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum398 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum399 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum399 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138088) =
      [(26614, 2), (26615, 2), (26616, 2)])

/-- Fully split scalar CSR row 138089, above 307891. -/
theorem row_138089 : ordinaryPi (FullData.A.row (138089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307891) := ⟨Elkies28.K28Q023.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138089 : Fin 149155) 307891
    Elkies28.K28Q023.datum001.translatedRoot Elkies28.K28Q023.datum002.translatedRoot Elkies28.K28Q023.datum003.translatedRoot
    Elkies28.K28Q023.datum001.exponent Elkies28.K28Q023.datum002.exponent Elkies28.K28Q023.datum003.exponent
    Elkies28.K28Q023.datum001.root Elkies28.K28Q023.datum002.root Elkies28.K28Q023.datum003.root
    26618 26619 26620
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum001 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum001 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum002 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum002 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum002 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum003 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum003 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26620, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138089) =
      [(26618, 2), (26619, 2), (26620, 2)])

/-- Fully split scalar CSR row 138090, above 307919. -/
theorem row_138090 : ordinaryPi (FullData.A.row (138090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307919) := ⟨Elkies28.K28Q023.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138090 : Fin 149155) 307919
    Elkies28.K28Q023.datum004.translatedRoot Elkies28.K28Q023.datum005.translatedRoot Elkies28.K28Q023.datum006.translatedRoot
    Elkies28.K28Q023.datum004.exponent Elkies28.K28Q023.datum005.exponent Elkies28.K28Q023.datum006.exponent
    Elkies28.K28Q023.datum004.root Elkies28.K28Q023.datum005.root Elkies28.K28Q023.datum006.root
    26621 26622 26623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum004 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum004 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum005 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum005 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum006 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum006 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138090) =
      [(26621, 2), (26622, 2), (26623, 2)])

/-- Fully split scalar CSR row 138091, above 307969. -/
theorem row_138091 : ordinaryPi (FullData.A.row (138091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 307969) := ⟨Elkies28.K28Q023.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138091 : Fin 149155) 307969
    Elkies28.K28Q023.datum007.translatedRoot Elkies28.K28Q023.datum008.translatedRoot Elkies28.K28Q023.datum009.translatedRoot
    Elkies28.K28Q023.datum007.exponent Elkies28.K28Q023.datum008.exponent Elkies28.K28Q023.datum009.exponent
    Elkies28.K28Q023.datum007.root Elkies28.K28Q023.datum008.root Elkies28.K28Q023.datum009.root
    26624 26625 26626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum007 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum007 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum008 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum008 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum009 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum009 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138091) =
      [(26624, 2), (26625, 2), (26626, 2)])

/-- Fully split scalar CSR row 138092, above 308219. -/
theorem row_138092 : ordinaryPi (FullData.A.row (138092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 308219) := ⟨Elkies28.K28Q023.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138092 : Fin 149155) 308219
    Elkies28.K28Q023.datum021.translatedRoot Elkies28.K28Q023.datum022.translatedRoot Elkies28.K28Q023.datum023.translatedRoot
    Elkies28.K28Q023.datum021.exponent Elkies28.K28Q023.datum022.exponent Elkies28.K28Q023.datum023.exponent
    Elkies28.K28Q023.datum021.root Elkies28.K28Q023.datum022.root Elkies28.K28Q023.datum023.root
    26638 26639 26640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum021 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum021 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum022 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum022 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum022 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum023 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum023 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138092) =
      [(26638, 2), (26639, 2), (26640, 2)])

/-- Fully split scalar CSR row 138093, above 308249. -/
theorem row_138093 : ordinaryPi (FullData.A.row (138093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 308249) := ⟨Elkies28.K28Q023.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138093 : Fin 149155) 308249
    Elkies28.K28Q023.datum024.translatedRoot Elkies28.K28Q023.datum025.translatedRoot Elkies28.K28Q023.datum026.translatedRoot
    Elkies28.K28Q023.datum024.exponent Elkies28.K28Q023.datum025.exponent Elkies28.K28Q023.datum026.exponent
    Elkies28.K28Q023.datum024.root Elkies28.K28Q023.datum025.root Elkies28.K28Q023.datum026.root
    26641 26642 26643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum024 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum024 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum025 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum025 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum026 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum026 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum026 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138093) =
      [(26641, 2), (26642, 2), (26643, 2)])

/-- Fully split scalar CSR row 138094, above 308309. -/
theorem row_138094 : ordinaryPi (FullData.A.row (138094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 308309) := ⟨Elkies28.K28Q023.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138094 : Fin 149155) 308309
    Elkies28.K28Q023.datum030.translatedRoot Elkies28.K28Q023.datum031.translatedRoot Elkies28.K28Q023.datum032.translatedRoot
    Elkies28.K28Q023.datum030.exponent Elkies28.K28Q023.datum031.exponent Elkies28.K28Q023.datum032.exponent
    Elkies28.K28Q023.datum030.root Elkies28.K28Q023.datum031.root Elkies28.K28Q023.datum032.root
    26647 26648 26649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum030 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum030 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum030 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum031 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum031 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum032 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum032 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum032 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138094) =
      [(26647, 2), (26648, 2), (26649, 2)])

/-- Fully split scalar CSR row 138095, above 308327. -/
theorem row_138095 : ordinaryPi (FullData.A.row (138095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 308327) := ⟨Elkies28.K28Q023.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138095 : Fin 149155) 308327
    Elkies28.K28Q023.datum034.translatedRoot Elkies28.K28Q023.datum035.translatedRoot Elkies28.K28Q023.datum036.translatedRoot
    Elkies28.K28Q023.datum034.exponent Elkies28.K28Q023.datum035.exponent Elkies28.K28Q023.datum036.exponent
    Elkies28.K28Q023.datum034.root Elkies28.K28Q023.datum035.root Elkies28.K28Q023.datum036.root
    26651 26652 26653
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum034 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum034 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum034 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum035 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum035 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum035 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum036 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum036 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26653, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138095) =
      [(26651, 2), (26652, 2), (26653, 2)])

/-- Fully split scalar CSR row 138096, above 308333. -/
theorem row_138096 : ordinaryPi (FullData.A.row (138096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 308333) := ⟨Elkies28.K28Q023.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138096 : Fin 149155) 308333
    Elkies28.K28Q023.datum037.translatedRoot Elkies28.K28Q023.datum038.translatedRoot Elkies28.K28Q023.datum039.translatedRoot
    Elkies28.K28Q023.datum037.exponent Elkies28.K28Q023.datum038.exponent Elkies28.K28Q023.datum039.exponent
    Elkies28.K28Q023.datum037.root Elkies28.K28Q023.datum038.root Elkies28.K28Q023.datum039.root
    26654 26655 26656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum037 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum037 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum038 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum038 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum039 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum039 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138096) =
      [(26654, 2), (26655, 2), (26656, 2)])

/-- Fully split scalar CSR row 138097, above 308437. -/
theorem row_138097 : ordinaryPi (FullData.A.row (138097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 308437) := ⟨Elkies28.K28Q023.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138097 : Fin 149155) 308437
    Elkies28.K28Q023.datum043.translatedRoot Elkies28.K28Q023.datum044.translatedRoot Elkies28.K28Q023.datum045.translatedRoot
    Elkies28.K28Q023.datum043.exponent Elkies28.K28Q023.datum044.exponent Elkies28.K28Q023.datum045.exponent
    Elkies28.K28Q023.datum043.root Elkies28.K28Q023.datum044.root Elkies28.K28Q023.datum045.root
    26660 26661 26662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum043 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum043 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum044 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum044 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum045 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum045 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum045 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138097) =
      [(26660, 2), (26661, 2), (26662, 2)])

/-- Fully split scalar CSR row 138098, above 308569. -/
theorem row_138098 : ordinaryPi (FullData.A.row (138098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 308569) := ⟨Elkies28.K28Q023.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138098 : Fin 149155) 308569
    Elkies28.K28Q023.datum055.translatedRoot Elkies28.K28Q023.datum056.translatedRoot Elkies28.K28Q023.datum057.translatedRoot
    Elkies28.K28Q023.datum055.exponent Elkies28.K28Q023.datum056.exponent Elkies28.K28Q023.datum057.exponent
    Elkies28.K28Q023.datum055.root Elkies28.K28Q023.datum056.root Elkies28.K28Q023.datum057.root
    26672 26673 26674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum055 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum055 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum056 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum056 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum057 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum057 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138098) =
      [(26672, 2), (26673, 2), (26674, 2)])

/-- Fully split scalar CSR row 138099, above 308597. -/
theorem row_138099 : ordinaryPi (FullData.A.row (138099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 308597) := ⟨Elkies28.K28Q023.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138099 : Fin 149155) 308597
    Elkies28.K28Q023.datum060.translatedRoot Elkies28.K28Q023.datum061.translatedRoot Elkies28.K28Q023.datum062.translatedRoot
    Elkies28.K28Q023.datum060.exponent Elkies28.K28Q023.datum061.exponent Elkies28.K28Q023.datum062.exponent
    Elkies28.K28Q023.datum060.root Elkies28.K28Q023.datum061.root Elkies28.K28Q023.datum062.root
    26677 26678 26679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum060 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum060 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum061 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum061 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum062 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum062 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138099) =
      [(26677, 2), (26678, 2), (26679, 2)])

/-- Fully split scalar CSR row 138100, above 308621. -/
theorem row_138100 : ordinaryPi (FullData.A.row (138100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 308621) := ⟨Elkies28.K28Q023.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138100 : Fin 149155) 308621
    Elkies28.K28Q023.datum063.translatedRoot Elkies28.K28Q023.datum064.translatedRoot Elkies28.K28Q023.datum065.translatedRoot
    Elkies28.K28Q023.datum063.exponent Elkies28.K28Q023.datum064.exponent Elkies28.K28Q023.datum065.exponent
    Elkies28.K28Q023.datum063.root Elkies28.K28Q023.datum064.root Elkies28.K28Q023.datum065.root
    26680 26681 26682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum063 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum063 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum064 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum064 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum065 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum065 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138100) =
      [(26680, 2), (26681, 2), (26682, 2)])

/-- Fully split scalar CSR row 138101, above 308681. -/
theorem row_138101 : ordinaryPi (FullData.A.row (138101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 308681) := ⟨Elkies28.K28Q023.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138101 : Fin 149155) 308681
    Elkies28.K28Q023.datum067.translatedRoot Elkies28.K28Q023.datum068.translatedRoot Elkies28.K28Q023.datum069.translatedRoot
    Elkies28.K28Q023.datum067.exponent Elkies28.K28Q023.datum068.exponent Elkies28.K28Q023.datum069.exponent
    Elkies28.K28Q023.datum067.root Elkies28.K28Q023.datum068.root Elkies28.K28Q023.datum069.root
    26684 26685 26686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum067 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum067 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum068 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum068 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum069 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum069 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138101) =
      [(26684, 2), (26685, 2), (26686, 2)])

/-- Fully split scalar CSR row 138102, above 308773. -/
theorem row_138102 : ordinaryPi (FullData.A.row (138102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 308773) := ⟨Elkies28.K28Q023.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138102 : Fin 149155) 308773
    Elkies28.K28Q023.datum073.translatedRoot Elkies28.K28Q023.datum074.translatedRoot Elkies28.K28Q023.datum075.translatedRoot
    Elkies28.K28Q023.datum073.exponent Elkies28.K28Q023.datum074.exponent Elkies28.K28Q023.datum075.exponent
    Elkies28.K28Q023.datum073.root Elkies28.K28Q023.datum074.root Elkies28.K28Q023.datum075.root
    26690 26691 26692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum073 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum073 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum074 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum074 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum074 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum075 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum075 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138102) =
      [(26690, 2), (26691, 2), (26692, 2)])

/-- Fully split scalar CSR row 138103, above 308801. -/
theorem row_138103 : ordinaryPi (FullData.A.row (138103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 308801) := ⟨Elkies28.K28Q023.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138103 : Fin 149155) 308801
    Elkies28.K28Q023.datum076.translatedRoot Elkies28.K28Q023.datum077.translatedRoot Elkies28.K28Q023.datum078.translatedRoot
    Elkies28.K28Q023.datum076.exponent Elkies28.K28Q023.datum077.exponent Elkies28.K28Q023.datum078.exponent
    Elkies28.K28Q023.datum076.root Elkies28.K28Q023.datum077.root Elkies28.K28Q023.datum078.root
    26693 26694 26695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum076 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum076 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum077 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum077 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum078 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum078 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138103) =
      [(26693, 2), (26694, 2), (26695, 2)])

/-- Fully split scalar CSR row 138104, above 309007. -/
theorem row_138104 : ordinaryPi (FullData.A.row (138104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309007) := ⟨Elkies28.K28Q023.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138104 : Fin 149155) 309007
    Elkies28.K28Q023.datum089.translatedRoot Elkies28.K28Q023.datum090.translatedRoot Elkies28.K28Q023.datum091.translatedRoot
    Elkies28.K28Q023.datum089.exponent Elkies28.K28Q023.datum090.exponent Elkies28.K28Q023.datum091.exponent
    Elkies28.K28Q023.datum089.root Elkies28.K28Q023.datum090.root Elkies28.K28Q023.datum091.root
    26706 26707 26708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum089 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum089 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum090 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum090 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum091 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum091 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138104) =
      [(26706, 2), (26707, 2), (26708, 2)])

/-- Fully split scalar CSR row 138105, above 309031. -/
theorem row_138105 : ordinaryPi (FullData.A.row (138105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309031) := ⟨Elkies28.K28Q023.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138105 : Fin 149155) 309031
    Elkies28.K28Q023.datum094.translatedRoot Elkies28.K28Q023.datum095.translatedRoot Elkies28.K28Q023.datum096.translatedRoot
    Elkies28.K28Q023.datum094.exponent Elkies28.K28Q023.datum095.exponent Elkies28.K28Q023.datum096.exponent
    Elkies28.K28Q023.datum094.root Elkies28.K28Q023.datum095.root Elkies28.K28Q023.datum096.root
    26711 26712 26713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum094 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum094 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum095 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum095 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum096 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum096 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138105) =
      [(26711, 2), (26712, 2), (26713, 2)])

/-- Fully split scalar CSR row 138106, above 309091. -/
theorem row_138106 : ordinaryPi (FullData.A.row (138106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309091) := ⟨Elkies28.K28Q023.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138106 : Fin 149155) 309091
    Elkies28.K28Q023.datum099.translatedRoot Elkies28.K28Q023.datum100.translatedRoot Elkies28.K28Q023.datum101.translatedRoot
    Elkies28.K28Q023.datum099.exponent Elkies28.K28Q023.datum100.exponent Elkies28.K28Q023.datum101.exponent
    Elkies28.K28Q023.datum099.root Elkies28.K28Q023.datum100.root Elkies28.K28Q023.datum101.root
    26716 26717 26718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum099 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum099 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum100 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum100 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum101 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum101 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138106) =
      [(26716, 2), (26717, 2), (26718, 2)])

/-- Fully split scalar CSR row 138107, above 309173. -/
theorem row_138107 : ordinaryPi (FullData.A.row (138107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309173) := ⟨Elkies28.K28Q023.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138107 : Fin 149155) 309173
    Elkies28.K28Q023.datum109.translatedRoot Elkies28.K28Q023.datum110.translatedRoot Elkies28.K28Q023.datum111.translatedRoot
    Elkies28.K28Q023.datum109.exponent Elkies28.K28Q023.datum110.exponent Elkies28.K28Q023.datum111.exponent
    Elkies28.K28Q023.datum109.root Elkies28.K28Q023.datum110.root Elkies28.K28Q023.datum111.root
    26726 26727 26728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum109 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum109 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum109 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum110 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum110 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum111 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum111 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138107) =
      [(26726, 2), (26727, 2), (26728, 2)])

/-- Fully split scalar CSR row 138108, above 309223. -/
theorem row_138108 : ordinaryPi (FullData.A.row (138108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309223) := ⟨Elkies28.K28Q023.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138108 : Fin 149155) 309223
    Elkies28.K28Q023.datum112.translatedRoot Elkies28.K28Q023.datum113.translatedRoot Elkies28.K28Q023.datum114.translatedRoot
    Elkies28.K28Q023.datum112.exponent Elkies28.K28Q023.datum113.exponent Elkies28.K28Q023.datum114.exponent
    Elkies28.K28Q023.datum112.root Elkies28.K28Q023.datum113.root Elkies28.K28Q023.datum114.root
    26729 26730 26731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum112 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum112 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum113 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum113 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum113 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum114 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum114 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138108) =
      [(26729, 2), (26730, 2), (26731, 2)])

/-- Fully split scalar CSR row 138109, above 309251. -/
theorem row_138109 : ordinaryPi (FullData.A.row (138109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309251) := ⟨Elkies28.K28Q023.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138109 : Fin 149155) 309251
    Elkies28.K28Q023.datum116.translatedRoot Elkies28.K28Q023.datum117.translatedRoot Elkies28.K28Q023.datum118.translatedRoot
    Elkies28.K28Q023.datum116.exponent Elkies28.K28Q023.datum117.exponent Elkies28.K28Q023.datum118.exponent
    Elkies28.K28Q023.datum116.root Elkies28.K28Q023.datum117.root Elkies28.K28Q023.datum118.root
    26733 26734 26735
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum116 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum116 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum117 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum117 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum117 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum118 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum118 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum118 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26735, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138109) =
      [(26733, 2), (26734, 2), (26735, 2)])

/-- Fully split scalar CSR row 138110, above 309269. -/
theorem row_138110 : ordinaryPi (FullData.A.row (138110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309269) := ⟨Elkies28.K28Q023.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138110 : Fin 149155) 309269
    Elkies28.K28Q023.datum119.translatedRoot Elkies28.K28Q023.datum120.translatedRoot Elkies28.K28Q023.datum121.translatedRoot
    Elkies28.K28Q023.datum119.exponent Elkies28.K28Q023.datum120.exponent Elkies28.K28Q023.datum121.exponent
    Elkies28.K28Q023.datum119.root Elkies28.K28Q023.datum120.root Elkies28.K28Q023.datum121.root
    26736 26737 26738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum119 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum119 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum119 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum120 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum120 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum121 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum121 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138110) =
      [(26736, 2), (26737, 2), (26738, 2)])

/-- Fully split scalar CSR row 138111, above 309293. -/
theorem row_138111 : ordinaryPi (FullData.A.row (138111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309293) := ⟨Elkies28.K28Q023.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138111 : Fin 149155) 309293
    Elkies28.K28Q023.datum123.translatedRoot Elkies28.K28Q023.datum124.translatedRoot Elkies28.K28Q023.datum125.translatedRoot
    Elkies28.K28Q023.datum123.exponent Elkies28.K28Q023.datum124.exponent Elkies28.K28Q023.datum125.exponent
    Elkies28.K28Q023.datum123.root Elkies28.K28Q023.datum124.root Elkies28.K28Q023.datum125.root
    26740 26741 26742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum123 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum123 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum124 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum124 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum125 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum125 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138111) =
      [(26740, 2), (26741, 2), (26742, 2)])

/-- Fully split scalar CSR row 138112, above 309317. -/
theorem row_138112 : ordinaryPi (FullData.A.row (138112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309317) := ⟨Elkies28.K28Q023.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138112 : Fin 149155) 309317
    Elkies28.K28Q023.datum127.translatedRoot Elkies28.K28Q023.datum128.translatedRoot Elkies28.K28Q023.datum129.translatedRoot
    Elkies28.K28Q023.datum127.exponent Elkies28.K28Q023.datum128.exponent Elkies28.K28Q023.datum129.exponent
    Elkies28.K28Q023.datum127.root Elkies28.K28Q023.datum128.root Elkies28.K28Q023.datum129.root
    26744 26745 26746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum127 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum127 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum128 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum128 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum129 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum129 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138112) =
      [(26744, 2), (26745, 2), (26746, 2)])

/-- Fully split scalar CSR row 138113, above 309359. -/
theorem row_138113 : ordinaryPi (FullData.A.row (138113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309359) := ⟨Elkies28.K28Q023.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138113 : Fin 149155) 309359
    Elkies28.K28Q023.datum130.translatedRoot Elkies28.K28Q023.datum131.translatedRoot Elkies28.K28Q023.datum132.translatedRoot
    Elkies28.K28Q023.datum130.exponent Elkies28.K28Q023.datum131.exponent Elkies28.K28Q023.datum132.exponent
    Elkies28.K28Q023.datum130.root Elkies28.K28Q023.datum131.root Elkies28.K28Q023.datum132.root
    26747 26748 26749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum130 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum130 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum130 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum131 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum131 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum131 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum132 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum132 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum132 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138113) =
      [(26747, 2), (26748, 2), (26749, 2)])

/-- Fully split scalar CSR row 138114, above 309391. -/
theorem row_138114 : ordinaryPi (FullData.A.row (138114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309391) := ⟨Elkies28.K28Q023.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138114 : Fin 149155) 309391
    Elkies28.K28Q023.datum133.translatedRoot Elkies28.K28Q023.datum134.translatedRoot Elkies28.K28Q023.datum135.translatedRoot
    Elkies28.K28Q023.datum133.exponent Elkies28.K28Q023.datum134.exponent Elkies28.K28Q023.datum135.exponent
    Elkies28.K28Q023.datum133.root Elkies28.K28Q023.datum134.root Elkies28.K28Q023.datum135.root
    26750 26751 26752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum133 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum133 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum133 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum134 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum134 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum134 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum135 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum135 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138114) =
      [(26750, 2), (26751, 2), (26752, 2)])

/-- Fully split scalar CSR row 138115, above 309457. -/
theorem row_138115 : ordinaryPi (FullData.A.row (138115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309457) := ⟨Elkies28.K28Q023.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138115 : Fin 149155) 309457
    Elkies28.K28Q023.datum137.translatedRoot Elkies28.K28Q023.datum138.translatedRoot Elkies28.K28Q023.datum139.translatedRoot
    Elkies28.K28Q023.datum137.exponent Elkies28.K28Q023.datum138.exponent Elkies28.K28Q023.datum139.exponent
    Elkies28.K28Q023.datum137.root Elkies28.K28Q023.datum138.root Elkies28.K28Q023.datum139.root
    26754 26755 26756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum137 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum137 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum138 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum138 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum139 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum139 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138115) =
      [(26754, 2), (26755, 2), (26756, 2)])

/-- Fully split scalar CSR row 138116, above 309599. -/
theorem row_138116 : ordinaryPi (FullData.A.row (138116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309599) := ⟨Elkies28.K28Q023.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138116 : Fin 149155) 309599
    Elkies28.K28Q023.datum145.translatedRoot Elkies28.K28Q023.datum146.translatedRoot Elkies28.K28Q023.datum147.translatedRoot
    Elkies28.K28Q023.datum145.exponent Elkies28.K28Q023.datum146.exponent Elkies28.K28Q023.datum147.exponent
    Elkies28.K28Q023.datum145.root Elkies28.K28Q023.datum146.root Elkies28.K28Q023.datum147.root
    26762 26763 26764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum145 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum145 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum146 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum146 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum147 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum147 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138116) =
      [(26762, 2), (26763, 2), (26764, 2)])

/-- Fully split scalar CSR row 138117, above 309779. -/
theorem row_138117 : ordinaryPi (FullData.A.row (138117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309779) := ⟨Elkies28.K28Q023.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138117 : Fin 149155) 309779
    Elkies28.K28Q023.datum155.translatedRoot Elkies28.K28Q023.datum156.translatedRoot Elkies28.K28Q023.datum157.translatedRoot
    Elkies28.K28Q023.datum155.exponent Elkies28.K28Q023.datum156.exponent Elkies28.K28Q023.datum157.exponent
    Elkies28.K28Q023.datum155.root Elkies28.K28Q023.datum156.root Elkies28.K28Q023.datum157.root
    26772 26773 26774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum155 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum155 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum156 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum156 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum157 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum157 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum157 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138117) =
      [(26772, 2), (26773, 2), (26774, 2)])

/-- Fully split scalar CSR row 138118, above 309853. -/
theorem row_138118 : ordinaryPi (FullData.A.row (138118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 309853) := ⟨Elkies28.K28Q023.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138118 : Fin 149155) 309853
    Elkies28.K28Q023.datum162.translatedRoot Elkies28.K28Q023.datum163.translatedRoot Elkies28.K28Q023.datum164.translatedRoot
    Elkies28.K28Q023.datum162.exponent Elkies28.K28Q023.datum163.exponent Elkies28.K28Q023.datum164.exponent
    Elkies28.K28Q023.datum162.root Elkies28.K28Q023.datum163.root Elkies28.K28Q023.datum164.root
    26779 26780 26781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum162 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum162 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum162 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum163 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum163 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum164 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum164 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138118) =
      [(26779, 2), (26780, 2), (26781, 2)])

/-- Fully split scalar CSR row 138119, above 310027. -/
theorem row_138119 : ordinaryPi (FullData.A.row (138119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 310027) := ⟨Elkies28.K28Q023.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138119 : Fin 149155) 310027
    Elkies28.K28Q023.datum172.translatedRoot Elkies28.K28Q023.datum173.translatedRoot Elkies28.K28Q023.datum174.translatedRoot
    Elkies28.K28Q023.datum172.exponent Elkies28.K28Q023.datum173.exponent Elkies28.K28Q023.datum174.exponent
    Elkies28.K28Q023.datum172.root Elkies28.K28Q023.datum173.root Elkies28.K28Q023.datum174.root
    26789 26790 26791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum172 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum172 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum172 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum173 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum173 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum174 ∈ Elkies28.K28C133.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum174 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138119) =
      [(26789, 2), (26790, 2), (26791, 2)])

/-- Fully split scalar CSR row 138120, above 310357. -/
theorem row_138120 : ordinaryPi (FullData.A.row (138120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 310357) := ⟨Elkies28.K28Q023.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138120 : Fin 149155) 310357
    Elkies28.K28Q023.datum193.translatedRoot Elkies28.K28Q023.datum194.translatedRoot Elkies28.K28Q023.datum195.translatedRoot
    Elkies28.K28Q023.datum193.exponent Elkies28.K28Q023.datum194.exponent Elkies28.K28Q023.datum195.exponent
    Elkies28.K28Q023.datum193.root Elkies28.K28Q023.datum194.root Elkies28.K28Q023.datum195.root
    26810 26811 26812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum193 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum193 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum194 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum194 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum195 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum195 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138120) =
      [(26810, 2), (26811, 2), (26812, 2)])

/-- Fully split scalar CSR row 138121, above 310439. -/
theorem row_138121 : ordinaryPi (FullData.A.row (138121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 310439) := ⟨Elkies28.K28Q023.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138121 : Fin 149155) 310439
    Elkies28.K28Q023.datum200.translatedRoot Elkies28.K28Q023.datum201.translatedRoot Elkies28.K28Q023.datum202.translatedRoot
    Elkies28.K28Q023.datum200.exponent Elkies28.K28Q023.datum201.exponent Elkies28.K28Q023.datum202.exponent
    Elkies28.K28Q023.datum200.root Elkies28.K28Q023.datum201.root Elkies28.K28Q023.datum202.root
    26817 26818 26819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum200 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum200 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum201 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum201 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum202 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum202 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138121) =
      [(26817, 2), (26818, 2), (26819, 2)])

/-- Fully split scalar CSR row 138122, above 310547. -/
theorem row_138122 : ordinaryPi (FullData.A.row (138122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 310547) := ⟨Elkies28.K28Q023.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138122 : Fin 149155) 310547
    Elkies28.K28Q023.datum206.translatedRoot Elkies28.K28Q023.datum207.translatedRoot Elkies28.K28Q023.datum208.translatedRoot
    Elkies28.K28Q023.datum206.exponent Elkies28.K28Q023.datum207.exponent Elkies28.K28Q023.datum208.exponent
    Elkies28.K28Q023.datum206.root Elkies28.K28Q023.datum207.root Elkies28.K28Q023.datum208.root
    26823 26824 26825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum206 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum206 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum207 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum207 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum208 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum208 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138122) =
      [(26823, 2), (26824, 2), (26825, 2)])

/-- Fully split scalar CSR row 138123, above 310643. -/
theorem row_138123 : ordinaryPi (FullData.A.row (138123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 310643) := ⟨Elkies28.K28Q023.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138123 : Fin 149155) 310643
    Elkies28.K28Q023.datum213.translatedRoot Elkies28.K28Q023.datum214.translatedRoot Elkies28.K28Q023.datum215.translatedRoot
    Elkies28.K28Q023.datum213.exponent Elkies28.K28Q023.datum214.exponent Elkies28.K28Q023.datum215.exponent
    Elkies28.K28Q023.datum213.root Elkies28.K28Q023.datum214.root Elkies28.K28Q023.datum215.root
    26830 26831 26832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum213 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum213 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum214 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum214 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum215 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum215 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138123) =
      [(26830, 2), (26831, 2), (26832, 2)])

/-- Fully split scalar CSR row 138124, above 310721. -/
theorem row_138124 : ordinaryPi (FullData.A.row (138124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 310721) := ⟨Elkies28.K28Q023.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138124 : Fin 149155) 310721
    Elkies28.K28Q023.datum219.translatedRoot Elkies28.K28Q023.datum220.translatedRoot Elkies28.K28Q023.datum221.translatedRoot
    Elkies28.K28Q023.datum219.exponent Elkies28.K28Q023.datum220.exponent Elkies28.K28Q023.datum221.exponent
    Elkies28.K28Q023.datum219.root Elkies28.K28Q023.datum220.root Elkies28.K28Q023.datum221.root
    26836 26837 26838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum219 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum219 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum220 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum220 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum221 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum221 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138124) =
      [(26836, 2), (26837, 2), (26838, 2)])

/-- Fully split scalar CSR row 138125, above 310727. -/
theorem row_138125 : ordinaryPi (FullData.A.row (138125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 310727) := ⟨Elkies28.K28Q023.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138125 : Fin 149155) 310727
    Elkies28.K28Q023.datum222.translatedRoot Elkies28.K28Q023.datum223.translatedRoot Elkies28.K28Q023.datum224.translatedRoot
    Elkies28.K28Q023.datum222.exponent Elkies28.K28Q023.datum223.exponent Elkies28.K28Q023.datum224.exponent
    Elkies28.K28Q023.datum222.root Elkies28.K28Q023.datum223.root Elkies28.K28Q023.datum224.root
    26839 26840 26841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum222 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum222 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum223 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum223 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum224 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum224 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138125) =
      [(26839, 2), (26840, 2), (26841, 2)])

/-- Fully split scalar CSR row 138126, above 310771. -/
theorem row_138126 : ordinaryPi (FullData.A.row (138126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 310771) := ⟨Elkies28.K28Q023.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138126 : Fin 149155) 310771
    Elkies28.K28Q023.datum228.translatedRoot Elkies28.K28Q023.datum229.translatedRoot Elkies28.K28Q023.datum230.translatedRoot
    Elkies28.K28Q023.datum228.exponent Elkies28.K28Q023.datum229.exponent Elkies28.K28Q023.datum230.exponent
    Elkies28.K28Q023.datum228.root Elkies28.K28Q023.datum229.root Elkies28.K28Q023.datum230.root
    26845 26846 26847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum228 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum228 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum229 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum229 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum230 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum230 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138126) =
      [(26845, 2), (26846, 2), (26847, 2)])

/-- Fully split scalar CSR row 138127, above 310829. -/
theorem row_138127 : ordinaryPi (FullData.A.row (138127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 310829) := ⟨Elkies28.K28Q023.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138127 : Fin 149155) 310829
    Elkies28.K28Q023.datum234.translatedRoot Elkies28.K28Q023.datum235.translatedRoot Elkies28.K28Q023.datum236.translatedRoot
    Elkies28.K28Q023.datum234.exponent Elkies28.K28Q023.datum235.exponent Elkies28.K28Q023.datum236.exponent
    Elkies28.K28Q023.datum234.root Elkies28.K28Q023.datum235.root Elkies28.K28Q023.datum236.root
    26851 26852 26853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum234 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum234 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum235 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum235 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum236 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum236 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138127) =
      [(26851, 2), (26852, 2), (26853, 2)])

/-- Fully split scalar CSR row 138128, above 310867. -/
theorem row_138128 : ordinaryPi (FullData.A.row (138128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 310867) := ⟨Elkies28.K28Q023.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138128 : Fin 149155) 310867
    Elkies28.K28Q023.datum239.translatedRoot Elkies28.K28Q023.datum240.translatedRoot Elkies28.K28Q023.datum241.translatedRoot
    Elkies28.K28Q023.datum239.exponent Elkies28.K28Q023.datum240.exponent Elkies28.K28Q023.datum241.exponent
    Elkies28.K28Q023.datum239.root Elkies28.K28Q023.datum240.root Elkies28.K28Q023.datum241.root
    26856 26857 26858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum239 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum239 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum239 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum240 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum240 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum240 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum241 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum241 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138128) =
      [(26856, 2), (26857, 2), (26858, 2)])

/-- Fully split scalar CSR row 138129, above 310883. -/
theorem row_138129 : ordinaryPi (FullData.A.row (138129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 310883) := ⟨Elkies28.K28Q023.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138129 : Fin 149155) 310883
    Elkies28.K28Q023.datum242.translatedRoot Elkies28.K28Q023.datum243.translatedRoot Elkies28.K28Q023.datum244.translatedRoot
    Elkies28.K28Q023.datum242.exponent Elkies28.K28Q023.datum243.exponent Elkies28.K28Q023.datum244.exponent
    Elkies28.K28Q023.datum242.root Elkies28.K28Q023.datum243.root Elkies28.K28Q023.datum244.root
    26859 26860 26861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum242 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum242 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum243 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum243 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum244 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum244 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138129) =
      [(26859, 2), (26860, 2), (26861, 2)])

/-- Fully split scalar CSR row 138130, above 311027. -/
theorem row_138130 : ordinaryPi (FullData.A.row (138130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311027) := ⟨Elkies28.K28Q023.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138130 : Fin 149155) 311027
    Elkies28.K28Q023.datum249.translatedRoot Elkies28.K28Q023.datum250.translatedRoot Elkies28.K28Q023.datum251.translatedRoot
    Elkies28.K28Q023.datum249.exponent Elkies28.K28Q023.datum250.exponent Elkies28.K28Q023.datum251.exponent
    Elkies28.K28Q023.datum249.root Elkies28.K28Q023.datum250.root Elkies28.K28Q023.datum251.root
    26866 26867 26868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum249 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum249 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum250 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum250 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum251 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum251 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138130) =
      [(26866, 2), (26867, 2), (26868, 2)])

/-- Fully split scalar CSR row 138131, above 311123. -/
theorem row_138131 : ordinaryPi (FullData.A.row (138131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311123) := ⟨Elkies28.K28Q023.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138131 : Fin 149155) 311123
    Elkies28.K28Q023.datum254.translatedRoot Elkies28.K28Q023.datum255.translatedRoot Elkies28.K28Q023.datum256.translatedRoot
    Elkies28.K28Q023.datum254.exponent Elkies28.K28Q023.datum255.exponent Elkies28.K28Q023.datum256.exponent
    Elkies28.K28Q023.datum254.root Elkies28.K28Q023.datum255.root Elkies28.K28Q023.datum256.root
    26871 26872 26873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum254 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum254 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum255 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum255 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum256 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum256 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138131) =
      [(26871, 2), (26872, 2), (26873, 2)])

/-- Fully split scalar CSR row 138132, above 311137. -/
theorem row_138132 : ordinaryPi (FullData.A.row (138132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311137) := ⟨Elkies28.K28Q023.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138132 : Fin 149155) 311137
    Elkies28.K28Q023.datum257.translatedRoot Elkies28.K28Q023.datum258.translatedRoot Elkies28.K28Q023.datum259.translatedRoot
    Elkies28.K28Q023.datum257.exponent Elkies28.K28Q023.datum258.exponent Elkies28.K28Q023.datum259.exponent
    Elkies28.K28Q023.datum257.root Elkies28.K28Q023.datum258.root Elkies28.K28Q023.datum259.root
    26874 26875 26876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum257 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum257 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum258 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum258 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum259 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum259 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138132) =
      [(26874, 2), (26875, 2), (26876, 2)])

/-- Fully split scalar CSR row 138133, above 311197. -/
theorem row_138133 : ordinaryPi (FullData.A.row (138133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311197) := ⟨Elkies28.K28Q023.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138133 : Fin 149155) 311197
    Elkies28.K28Q023.datum264.translatedRoot Elkies28.K28Q023.datum265.translatedRoot Elkies28.K28Q023.datum266.translatedRoot
    Elkies28.K28Q023.datum264.exponent Elkies28.K28Q023.datum265.exponent Elkies28.K28Q023.datum266.exponent
    Elkies28.K28Q023.datum264.root Elkies28.K28Q023.datum265.root Elkies28.K28Q023.datum266.root
    26881 26882 26883
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum264 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum264 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum265 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum265 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum266 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum266 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26883, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138133) =
      [(26881, 2), (26882, 2), (26883, 2)])

/-- Fully split scalar CSR row 138134, above 311203. -/
theorem row_138134 : ordinaryPi (FullData.A.row (138134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311203) := ⟨Elkies28.K28Q023.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138134 : Fin 149155) 311203
    Elkies28.K28Q023.datum267.translatedRoot Elkies28.K28Q023.datum268.translatedRoot Elkies28.K28Q023.datum269.translatedRoot
    Elkies28.K28Q023.datum267.exponent Elkies28.K28Q023.datum268.exponent Elkies28.K28Q023.datum269.exponent
    Elkies28.K28Q023.datum267.root Elkies28.K28Q023.datum268.root Elkies28.K28Q023.datum269.root
    26884 26885 26886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum267 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum267 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum268 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum268 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum269 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum269 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138134) =
      [(26884, 2), (26885, 2), (26886, 2)])

/-- Fully split scalar CSR row 138135, above 311237. -/
theorem row_138135 : ordinaryPi (FullData.A.row (138135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311237) := ⟨Elkies28.K28Q023.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138135 : Fin 149155) 311237
    Elkies28.K28Q023.datum270.translatedRoot Elkies28.K28Q023.datum271.translatedRoot Elkies28.K28Q023.datum272.translatedRoot
    Elkies28.K28Q023.datum270.exponent Elkies28.K28Q023.datum271.exponent Elkies28.K28Q023.datum272.exponent
    Elkies28.K28Q023.datum270.root Elkies28.K28Q023.datum271.root Elkies28.K28Q023.datum272.root
    26887 26888 26889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum270 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum270 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum271 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum271 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum272 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum272 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138135) =
      [(26887, 2), (26888, 2), (26889, 2)])

/-- Fully split scalar CSR row 138136, above 311329. -/
theorem row_138136 : ordinaryPi (FullData.A.row (138136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311329) := ⟨Elkies28.K28Q023.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138136 : Fin 149155) 311329
    Elkies28.K28Q023.datum277.translatedRoot Elkies28.K28Q023.datum278.translatedRoot Elkies28.K28Q023.datum279.translatedRoot
    Elkies28.K28Q023.datum277.exponent Elkies28.K28Q023.datum278.exponent Elkies28.K28Q023.datum279.exponent
    Elkies28.K28Q023.datum277.root Elkies28.K28Q023.datum278.root Elkies28.K28Q023.datum279.root
    26894 26895 26896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum277 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum277 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum278 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum278 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum279 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum279 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138136) =
      [(26894, 2), (26895, 2), (26896, 2)])

/-- Fully split scalar CSR row 138137, above 311371. -/
theorem row_138137 : ordinaryPi (FullData.A.row (138137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311371) := ⟨Elkies28.K28Q023.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138137 : Fin 149155) 311371
    Elkies28.K28Q023.datum281.translatedRoot Elkies28.K28Q023.datum282.translatedRoot Elkies28.K28Q023.datum283.translatedRoot
    Elkies28.K28Q023.datum281.exponent Elkies28.K28Q023.datum282.exponent Elkies28.K28Q023.datum283.exponent
    Elkies28.K28Q023.datum281.root Elkies28.K28Q023.datum282.root Elkies28.K28Q023.datum283.root
    26898 26899 26900
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum281 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum281 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum282 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum282 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum283 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum283 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26900, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138137) =
      [(26898, 2), (26899, 2), (26900, 2)])

/-- Fully split scalar CSR row 138138, above 311537. -/
theorem row_138138 : ordinaryPi (FullData.A.row (138138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311537) := ⟨Elkies28.K28Q023.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138138 : Fin 149155) 311537
    Elkies28.K28Q023.datum288.translatedRoot Elkies28.K28Q023.datum289.translatedRoot Elkies28.K28Q023.datum290.translatedRoot
    Elkies28.K28Q023.datum288.exponent Elkies28.K28Q023.datum289.exponent Elkies28.K28Q023.datum290.exponent
    Elkies28.K28Q023.datum288.root Elkies28.K28Q023.datum289.root Elkies28.K28Q023.datum290.root
    26905 26906 26907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum288 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum288 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum288 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum289 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum289 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum289 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum290 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum290 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum290 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138138) =
      [(26905, 2), (26906, 2), (26907, 2)])

/-- Fully split scalar CSR row 138139, above 311539. -/
theorem row_138139 : ordinaryPi (FullData.A.row (138139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311539) := ⟨Elkies28.K28Q023.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138139 : Fin 149155) 311539
    Elkies28.K28Q023.datum291.translatedRoot Elkies28.K28Q023.datum292.translatedRoot Elkies28.K28Q023.datum293.translatedRoot
    Elkies28.K28Q023.datum291.exponent Elkies28.K28Q023.datum292.exponent Elkies28.K28Q023.datum293.exponent
    Elkies28.K28Q023.datum291.root Elkies28.K28Q023.datum292.root Elkies28.K28Q023.datum293.root
    26908 26909 26910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum291 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum291 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum292 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum292 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum293 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum293 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138139) =
      [(26908, 2), (26909, 2), (26910, 2)])

/-- Fully split scalar CSR row 138140, above 311557. -/
theorem row_138140 : ordinaryPi (FullData.A.row (138140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311557) := ⟨Elkies28.K28Q023.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138140 : Fin 149155) 311557
    Elkies28.K28Q023.datum295.translatedRoot Elkies28.K28Q023.datum296.translatedRoot Elkies28.K28Q023.datum297.translatedRoot
    Elkies28.K28Q023.datum295.exponent Elkies28.K28Q023.datum296.exponent Elkies28.K28Q023.datum297.exponent
    Elkies28.K28Q023.datum295.root Elkies28.K28Q023.datum296.root Elkies28.K28Q023.datum297.root
    26912 26913 26914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum295 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum295 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum295 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum296 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum296 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum296 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum297 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum297 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum297 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138140) =
      [(26912, 2), (26913, 2), (26914, 2)])

/-- Fully split scalar CSR row 138141, above 311659. -/
theorem row_138141 : ordinaryPi (FullData.A.row (138141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311659) := ⟨Elkies28.K28Q023.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138141 : Fin 149155) 311659
    Elkies28.K28Q023.datum301.translatedRoot Elkies28.K28Q023.datum302.translatedRoot Elkies28.K28Q023.datum303.translatedRoot
    Elkies28.K28Q023.datum301.exponent Elkies28.K28Q023.datum302.exponent Elkies28.K28Q023.datum303.exponent
    Elkies28.K28Q023.datum301.root Elkies28.K28Q023.datum302.root Elkies28.K28Q023.datum303.root
    26918 26919 26920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum301 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum301 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum302 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum302 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum302 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum303 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum303 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138141) =
      [(26918, 2), (26919, 2), (26920, 2)])

/-- Fully split scalar CSR row 138142, above 311791. -/
theorem row_138142 : ordinaryPi (FullData.A.row (138142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311791) := ⟨Elkies28.K28Q023.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138142 : Fin 149155) 311791
    Elkies28.K28Q023.datum308.translatedRoot Elkies28.K28Q023.datum309.translatedRoot Elkies28.K28Q023.datum310.translatedRoot
    Elkies28.K28Q023.datum308.exponent Elkies28.K28Q023.datum309.exponent Elkies28.K28Q023.datum310.exponent
    Elkies28.K28Q023.datum308.root Elkies28.K28Q023.datum309.root Elkies28.K28Q023.datum310.root
    26925 26926 26927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum308 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum308 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum309 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum309 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum310 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum310 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138142) =
      [(26925, 2), (26926, 2), (26927, 2)])

/-- Fully split scalar CSR row 138143, above 311951. -/
theorem row_138143 : ordinaryPi (FullData.A.row (138143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311951) := ⟨Elkies28.K28Q023.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138143 : Fin 149155) 311951
    Elkies28.K28Q023.datum317.translatedRoot Elkies28.K28Q023.datum318.translatedRoot Elkies28.K28Q023.datum319.translatedRoot
    Elkies28.K28Q023.datum317.exponent Elkies28.K28Q023.datum318.exponent Elkies28.K28Q023.datum319.exponent
    Elkies28.K28Q023.datum317.root Elkies28.K28Q023.datum318.root Elkies28.K28Q023.datum319.root
    26934 26935 26936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum317 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum317 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum318 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum318 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum319 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum319 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138143) =
      [(26934, 2), (26935, 2), (26936, 2)])

/-- Fully split scalar CSR row 138144, above 311963. -/
theorem row_138144 : ordinaryPi (FullData.A.row (138144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 311963) := ⟨Elkies28.K28Q023.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138144 : Fin 149155) 311963
    Elkies28.K28Q023.datum321.translatedRoot Elkies28.K28Q023.datum322.translatedRoot Elkies28.K28Q023.datum323.translatedRoot
    Elkies28.K28Q023.datum321.exponent Elkies28.K28Q023.datum322.exponent Elkies28.K28Q023.datum323.exponent
    Elkies28.K28Q023.datum321.root Elkies28.K28Q023.datum322.root Elkies28.K28Q023.datum323.root
    26938 26939 26940
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum321 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum321 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum322 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum322 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum323 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum323 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26940, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138144) =
      [(26938, 2), (26939, 2), (26940, 2)])

/-- Fully split scalar CSR row 138145, above 312203. -/
theorem row_138145 : ordinaryPi (FullData.A.row (138145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312203) := ⟨Elkies28.K28Q023.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138145 : Fin 149155) 312203
    Elkies28.K28Q023.datum333.translatedRoot Elkies28.K28Q023.datum334.translatedRoot Elkies28.K28Q023.datum335.translatedRoot
    Elkies28.K28Q023.datum333.exponent Elkies28.K28Q023.datum334.exponent Elkies28.K28Q023.datum335.exponent
    Elkies28.K28Q023.datum333.root Elkies28.K28Q023.datum334.root Elkies28.K28Q023.datum335.root
    26950 26951 26952
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum333 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum333 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum334 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum334 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum335 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum335 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26952, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138145) =
      [(26950, 2), (26951, 2), (26952, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
