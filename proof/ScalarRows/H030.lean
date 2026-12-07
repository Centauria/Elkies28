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
/-- Fully split scalar CSR row 136646, above 198943. -/
theorem row_136646 : ordinaryPi (FullData.A.row (136646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198943) := ⟨Elkies28.K28Q001.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136646 : Fin 149155) 198943
    Elkies28.K28Q001.datum112.translatedRoot Elkies28.K28Q001.datum113.translatedRoot Elkies28.K28Q001.datum114.translatedRoot
    Elkies28.K28Q001.datum112.exponent Elkies28.K28Q001.datum113.exponent Elkies28.K28Q001.datum114.exponent
    Elkies28.K28Q001.datum112.root Elkies28.K28Q001.datum113.root Elkies28.K28Q001.datum114.root
    17929 17930 17931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum112 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum112 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum113 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum113 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum114 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum114 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136646) =
      [(17929, 2), (17930, 2), (17931, 2)])

/-- Fully split scalar CSR row 136647, above 198959. -/
theorem row_136647 : ordinaryPi (FullData.A.row (136647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 198959) := ⟨Elkies28.K28Q001.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136647 : Fin 149155) 198959
    Elkies28.K28Q001.datum116.translatedRoot Elkies28.K28Q001.datum117.translatedRoot Elkies28.K28Q001.datum118.translatedRoot
    Elkies28.K28Q001.datum116.exponent Elkies28.K28Q001.datum117.exponent Elkies28.K28Q001.datum118.exponent
    Elkies28.K28Q001.datum116.root Elkies28.K28Q001.datum117.root Elkies28.K28Q001.datum118.root
    17933 17934 17935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum116 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum116 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum117 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum117 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum118 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum118 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136647) =
      [(17933, 2), (17934, 2), (17935, 2)])

/-- Fully split scalar CSR row 136648, above 199103. -/
theorem row_136648 : ordinaryPi (FullData.A.row (136648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199103) := ⟨Elkies28.K28Q001.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136648 : Fin 149155) 199103
    Elkies28.K28Q001.datum127.translatedRoot Elkies28.K28Q001.datum128.translatedRoot Elkies28.K28Q001.datum129.translatedRoot
    Elkies28.K28Q001.datum127.exponent Elkies28.K28Q001.datum128.exponent Elkies28.K28Q001.datum129.exponent
    Elkies28.K28Q001.datum127.root Elkies28.K28Q001.datum128.root Elkies28.K28Q001.datum129.root
    17944 17945 17946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum127 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum127 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum127 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum128 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum128 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum128 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum129 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum129 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136648) =
      [(17944, 2), (17945, 2), (17946, 2)])

/-- Fully split scalar CSR row 136649, above 199151. -/
theorem row_136649 : ordinaryPi (FullData.A.row (136649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199151) := ⟨Elkies28.K28Q001.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136649 : Fin 149155) 199151
    Elkies28.K28Q001.datum131.translatedRoot Elkies28.K28Q001.datum132.translatedRoot Elkies28.K28Q001.datum133.translatedRoot
    Elkies28.K28Q001.datum131.exponent Elkies28.K28Q001.datum132.exponent Elkies28.K28Q001.datum133.exponent
    Elkies28.K28Q001.datum131.root Elkies28.K28Q001.datum132.root Elkies28.K28Q001.datum133.root
    17948 17949 17950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum131 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum131 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum132 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum132 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum133 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum133 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136649) =
      [(17948, 2), (17949, 2), (17950, 2)])

/-- Fully split scalar CSR row 136650, above 199289. -/
theorem row_136650 : ordinaryPi (FullData.A.row (136650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199289) := ⟨Elkies28.K28Q001.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136650 : Fin 149155) 199289
    Elkies28.K28Q001.datum138.translatedRoot Elkies28.K28Q001.datum139.translatedRoot Elkies28.K28Q001.datum140.translatedRoot
    Elkies28.K28Q001.datum138.exponent Elkies28.K28Q001.datum139.exponent Elkies28.K28Q001.datum140.exponent
    Elkies28.K28Q001.datum138.root Elkies28.K28Q001.datum139.root Elkies28.K28Q001.datum140.root
    17955 17956 17957
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum138 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum138 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum139 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum139 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum140 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum140 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17957, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136650) =
      [(17955, 2), (17956, 2), (17957, 2)])

/-- Fully split scalar CSR row 136651, above 199357. -/
theorem row_136651 : ordinaryPi (FullData.A.row (136651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199357) := ⟨Elkies28.K28Q001.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136651 : Fin 149155) 199357
    Elkies28.K28Q001.datum145.translatedRoot Elkies28.K28Q001.datum146.translatedRoot Elkies28.K28Q001.datum147.translatedRoot
    Elkies28.K28Q001.datum145.exponent Elkies28.K28Q001.datum146.exponent Elkies28.K28Q001.datum147.exponent
    Elkies28.K28Q001.datum145.root Elkies28.K28Q001.datum146.root Elkies28.K28Q001.datum147.root
    17962 17963 17964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum145 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum145 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum146 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum146 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum147 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum147 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136651) =
      [(17962, 2), (17963, 2), (17964, 2)])

/-- Fully split scalar CSR row 136652, above 199447. -/
theorem row_136652 : ordinaryPi (FullData.A.row (136652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199447) := ⟨Elkies28.K28Q001.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136652 : Fin 149155) 199447
    Elkies28.K28Q001.datum152.translatedRoot Elkies28.K28Q001.datum153.translatedRoot Elkies28.K28Q001.datum154.translatedRoot
    Elkies28.K28Q001.datum152.exponent Elkies28.K28Q001.datum153.exponent Elkies28.K28Q001.datum154.exponent
    Elkies28.K28Q001.datum152.root Elkies28.K28Q001.datum153.root Elkies28.K28Q001.datum154.root
    17969 17970 17971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum152 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum152 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum153 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum153 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum154 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum154 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136652) =
      [(17969, 2), (17970, 2), (17971, 2)])

/-- Fully split scalar CSR row 136653, above 199489. -/
theorem row_136653 : ordinaryPi (FullData.A.row (136653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199489) := ⟨Elkies28.K28Q001.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136653 : Fin 149155) 199489
    Elkies28.K28Q001.datum159.translatedRoot Elkies28.K28Q001.datum160.translatedRoot Elkies28.K28Q001.datum161.translatedRoot
    Elkies28.K28Q001.datum159.exponent Elkies28.K28Q001.datum160.exponent Elkies28.K28Q001.datum161.exponent
    Elkies28.K28Q001.datum159.root Elkies28.K28Q001.datum160.root Elkies28.K28Q001.datum161.root
    17976 17977 17978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum159 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum159 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum160 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum160 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum161 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum161 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136653) =
      [(17976, 2), (17977, 2), (17978, 2)])

/-- Fully split scalar CSR row 136654, above 199583. -/
theorem row_136654 : ordinaryPi (FullData.A.row (136654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199583) := ⟨Elkies28.K28Q001.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136654 : Fin 149155) 199583
    Elkies28.K28Q001.datum167.translatedRoot Elkies28.K28Q001.datum168.translatedRoot Elkies28.K28Q001.datum169.translatedRoot
    Elkies28.K28Q001.datum167.exponent Elkies28.K28Q001.datum168.exponent Elkies28.K28Q001.datum169.exponent
    Elkies28.K28Q001.datum167.root Elkies28.K28Q001.datum168.root Elkies28.K28Q001.datum169.root
    17984 17985 17986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum167 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum167 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum168 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum168 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum169 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum169 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136654) =
      [(17984, 2), (17985, 2), (17986, 2)])

/-- Fully split scalar CSR row 136655, above 199601. -/
theorem row_136655 : ordinaryPi (FullData.A.row (136655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199601) := ⟨Elkies28.K28Q001.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136655 : Fin 149155) 199601
    Elkies28.K28Q001.datum170.translatedRoot Elkies28.K28Q001.datum171.translatedRoot Elkies28.K28Q001.datum172.translatedRoot
    Elkies28.K28Q001.datum170.exponent Elkies28.K28Q001.datum171.exponent Elkies28.K28Q001.datum172.exponent
    Elkies28.K28Q001.datum170.root Elkies28.K28Q001.datum171.root Elkies28.K28Q001.datum172.root
    17987 17988 17989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum170 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum170 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum171 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum171 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum172 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum172 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136655) =
      [(17987, 2), (17988, 2), (17989, 2)])

/-- Fully split scalar CSR row 136656, above 199637. -/
theorem row_136656 : ordinaryPi (FullData.A.row (136656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199637) := ⟨Elkies28.K28Q001.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136656 : Fin 149155) 199637
    Elkies28.K28Q001.datum173.translatedRoot Elkies28.K28Q001.datum174.translatedRoot Elkies28.K28Q001.datum175.translatedRoot
    Elkies28.K28Q001.datum173.exponent Elkies28.K28Q001.datum174.exponent Elkies28.K28Q001.datum175.exponent
    Elkies28.K28Q001.datum173.root Elkies28.K28Q001.datum174.root Elkies28.K28Q001.datum175.root
    17990 17991 17992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum173 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum173 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum174 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum174 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum175 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum175 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136656) =
      [(17990, 2), (17991, 2), (17992, 2)])

/-- Fully split scalar CSR row 136657, above 199679. -/
theorem row_136657 : ordinaryPi (FullData.A.row (136657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199679) := ⟨Elkies28.K28Q001.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136657 : Fin 149155) 199679
    Elkies28.K28Q001.datum179.translatedRoot Elkies28.K28Q001.datum180.translatedRoot Elkies28.K28Q001.datum181.translatedRoot
    Elkies28.K28Q001.datum179.exponent Elkies28.K28Q001.datum180.exponent Elkies28.K28Q001.datum181.exponent
    Elkies28.K28Q001.datum179.root Elkies28.K28Q001.datum180.root Elkies28.K28Q001.datum181.root
    17996 17997 17998
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum179 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum179 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum180 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum180 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum180 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum181 ∈ Elkies28.K28C089.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum181 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨17998, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136657) =
      [(17996, 2), (17997, 2), (17998, 2)])

/-- Fully split scalar CSR row 136658, above 199751. -/
theorem row_136658 : ordinaryPi (FullData.A.row (136658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199751) := ⟨Elkies28.K28Q001.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136658 : Fin 149155) 199751
    Elkies28.K28Q001.datum185.translatedRoot Elkies28.K28Q001.datum186.translatedRoot Elkies28.K28Q001.datum187.translatedRoot
    Elkies28.K28Q001.datum185.exponent Elkies28.K28Q001.datum186.exponent Elkies28.K28Q001.datum187.exponent
    Elkies28.K28Q001.datum185.root Elkies28.K28Q001.datum186.root Elkies28.K28Q001.datum187.root
    18002 18003 18004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum185 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum185 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum186 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum186 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum187 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum187 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136658) =
      [(18002, 2), (18003, 2), (18004, 2)])

/-- Fully split scalar CSR row 136659, above 199777. -/
theorem row_136659 : ordinaryPi (FullData.A.row (136659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199777) := ⟨Elkies28.K28Q001.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136659 : Fin 149155) 199777
    Elkies28.K28Q001.datum189.translatedRoot Elkies28.K28Q001.datum190.translatedRoot Elkies28.K28Q001.datum191.translatedRoot
    Elkies28.K28Q001.datum189.exponent Elkies28.K28Q001.datum190.exponent Elkies28.K28Q001.datum191.exponent
    Elkies28.K28Q001.datum189.root Elkies28.K28Q001.datum190.root Elkies28.K28Q001.datum191.root
    18006 18007 18008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum189 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum189 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum189 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum190 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum190 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum191 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum191 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136659) =
      [(18006, 2), (18007, 2), (18008, 2)])

/-- Fully split scalar CSR row 136660, above 199783. -/
theorem row_136660 : ordinaryPi (FullData.A.row (136660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199783) := ⟨Elkies28.K28Q001.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136660 : Fin 149155) 199783
    Elkies28.K28Q001.datum192.translatedRoot Elkies28.K28Q001.datum193.translatedRoot Elkies28.K28Q001.datum194.translatedRoot
    Elkies28.K28Q001.datum192.exponent Elkies28.K28Q001.datum193.exponent Elkies28.K28Q001.datum194.exponent
    Elkies28.K28Q001.datum192.root Elkies28.K28Q001.datum193.root Elkies28.K28Q001.datum194.root
    18009 18010 18011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum192 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum192 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum193 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum193 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum194 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum194 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136660) =
      [(18009, 2), (18010, 2), (18011, 2)])

/-- Fully split scalar CSR row 136661, above 199813. -/
theorem row_136661 : ordinaryPi (FullData.A.row (136661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199813) := ⟨Elkies28.K28Q001.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136661 : Fin 149155) 199813
    Elkies28.K28Q001.datum196.translatedRoot Elkies28.K28Q001.datum197.translatedRoot Elkies28.K28Q001.datum198.translatedRoot
    Elkies28.K28Q001.datum196.exponent Elkies28.K28Q001.datum197.exponent Elkies28.K28Q001.datum198.exponent
    Elkies28.K28Q001.datum196.root Elkies28.K28Q001.datum197.root Elkies28.K28Q001.datum198.root
    18013 18014 18015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum196 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum196 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum196 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum197 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum197 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum198 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum198 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136661) =
      [(18013, 2), (18014, 2), (18015, 2)])

/-- Fully split scalar CSR row 136662, above 199873. -/
theorem row_136662 : ordinaryPi (FullData.A.row (136662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199873) := ⟨Elkies28.K28Q001.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136662 : Fin 149155) 199873
    Elkies28.K28Q001.datum201.translatedRoot Elkies28.K28Q001.datum202.translatedRoot Elkies28.K28Q001.datum203.translatedRoot
    Elkies28.K28Q001.datum201.exponent Elkies28.K28Q001.datum202.exponent Elkies28.K28Q001.datum203.exponent
    Elkies28.K28Q001.datum201.root Elkies28.K28Q001.datum202.root Elkies28.K28Q001.datum203.root
    18018 18019 18020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum201 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum201 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum201 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum202 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum202 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum203 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum203 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136662) =
      [(18018, 2), (18019, 2), (18020, 2)])

/-- Fully split scalar CSR row 136663, above 199877. -/
theorem row_136663 : ordinaryPi (FullData.A.row (136663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 199877) := ⟨Elkies28.K28Q001.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136663 : Fin 149155) 199877
    Elkies28.K28Q001.datum204.translatedRoot Elkies28.K28Q001.datum205.translatedRoot Elkies28.K28Q001.datum206.translatedRoot
    Elkies28.K28Q001.datum204.exponent Elkies28.K28Q001.datum205.exponent Elkies28.K28Q001.datum206.exponent
    Elkies28.K28Q001.datum204.root Elkies28.K28Q001.datum205.root Elkies28.K28Q001.datum206.root
    18021 18022 18023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum204 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum204 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum204 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum205 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum205 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum205 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum206 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum206 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum206 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136663) =
      [(18021, 2), (18022, 2), (18023, 2)])

/-- Fully split scalar CSR row 136664, above 200087. -/
theorem row_136664 : ordinaryPi (FullData.A.row (136664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 200087) := ⟨Elkies28.K28Q001.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136664 : Fin 149155) 200087
    Elkies28.K28Q001.datum215.translatedRoot Elkies28.K28Q001.datum216.translatedRoot Elkies28.K28Q001.datum217.translatedRoot
    Elkies28.K28Q001.datum215.exponent Elkies28.K28Q001.datum216.exponent Elkies28.K28Q001.datum217.exponent
    Elkies28.K28Q001.datum215.root Elkies28.K28Q001.datum216.root Elkies28.K28Q001.datum217.root
    18032 18033 18034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum215 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum215 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum216 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum216 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum216 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum217 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum217 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum217 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136664) =
      [(18032, 2), (18033, 2), (18034, 2)])

/-- Fully split scalar CSR row 136665, above 200159. -/
theorem row_136665 : ordinaryPi (FullData.A.row (136665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 200159) := ⟨Elkies28.K28Q001.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136665 : Fin 149155) 200159
    Elkies28.K28Q001.datum219.translatedRoot Elkies28.K28Q001.datum220.translatedRoot Elkies28.K28Q001.datum221.translatedRoot
    Elkies28.K28Q001.datum219.exponent Elkies28.K28Q001.datum220.exponent Elkies28.K28Q001.datum221.exponent
    Elkies28.K28Q001.datum219.root Elkies28.K28Q001.datum220.root Elkies28.K28Q001.datum221.root
    18036 18037 18038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum219 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum219 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum220 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum220 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum220 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum221 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum221 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum221 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136665) =
      [(18036, 2), (18037, 2), (18038, 2)])

/-- Fully split scalar CSR row 136666, above 200171. -/
theorem row_136666 : ordinaryPi (FullData.A.row (136666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 200171) := ⟨Elkies28.K28Q001.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136666 : Fin 149155) 200171
    Elkies28.K28Q001.datum222.translatedRoot Elkies28.K28Q001.datum223.translatedRoot Elkies28.K28Q001.datum224.translatedRoot
    Elkies28.K28Q001.datum222.exponent Elkies28.K28Q001.datum223.exponent Elkies28.K28Q001.datum224.exponent
    Elkies28.K28Q001.datum222.root Elkies28.K28Q001.datum223.root Elkies28.K28Q001.datum224.root
    18039 18040 18041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum222 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum222 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum222 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum223 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum223 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum223 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum224 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum224 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136666) =
      [(18039, 2), (18040, 2), (18041, 2)])

/-- Fully split scalar CSR row 136667, above 200257. -/
theorem row_136667 : ordinaryPi (FullData.A.row (136667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 200257) := ⟨Elkies28.K28Q001.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136667 : Fin 149155) 200257
    Elkies28.K28Q001.datum229.translatedRoot Elkies28.K28Q001.datum230.translatedRoot Elkies28.K28Q001.datum231.translatedRoot
    Elkies28.K28Q001.datum229.exponent Elkies28.K28Q001.datum230.exponent Elkies28.K28Q001.datum231.exponent
    Elkies28.K28Q001.datum229.root Elkies28.K28Q001.datum230.root Elkies28.K28Q001.datum231.root
    18046 18047 18048
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum229 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum229 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum229 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum230 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum230 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum230 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum231 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum231 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum231 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18048, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136667) =
      [(18046, 2), (18047, 2), (18048, 2)])

/-- Fully split scalar CSR row 136668, above 200371. -/
theorem row_136668 : ordinaryPi (FullData.A.row (136668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 200371) := ⟨Elkies28.K28Q001.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136668 : Fin 149155) 200371
    Elkies28.K28Q001.datum235.translatedRoot Elkies28.K28Q001.datum236.translatedRoot Elkies28.K28Q001.datum237.translatedRoot
    Elkies28.K28Q001.datum235.exponent Elkies28.K28Q001.datum236.exponent Elkies28.K28Q001.datum237.exponent
    Elkies28.K28Q001.datum235.root Elkies28.K28Q001.datum236.root Elkies28.K28Q001.datum237.root
    18052 18053 18054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum235 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum235 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum235 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum236 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum236 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum237 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum237 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136668) =
      [(18052, 2), (18053, 2), (18054, 2)])

/-- Fully split scalar CSR row 136669, above 200381. -/
theorem row_136669 : ordinaryPi (FullData.A.row (136669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 200381) := ⟨Elkies28.K28Q001.datum238.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136669 : Fin 149155) 200381
    Elkies28.K28Q001.datum238.translatedRoot Elkies28.K28Q001.datum239.translatedRoot Elkies28.K28Q001.datum240.translatedRoot
    Elkies28.K28Q001.datum238.exponent Elkies28.K28Q001.datum239.exponent Elkies28.K28Q001.datum240.exponent
    Elkies28.K28Q001.datum238.root Elkies28.K28Q001.datum239.root Elkies28.K28Q001.datum240.root
    18055 18056 18057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum238 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum238 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum238 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum239 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum239 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum239 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum240 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum240 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum240 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136669) =
      [(18055, 2), (18056, 2), (18057, 2)])

/-- Fully split scalar CSR row 136670, above 200383. -/
theorem row_136670 : ordinaryPi (FullData.A.row (136670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 200383) := ⟨Elkies28.K28Q001.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136670 : Fin 149155) 200383
    Elkies28.K28Q001.datum241.translatedRoot Elkies28.K28Q001.datum242.translatedRoot Elkies28.K28Q001.datum243.translatedRoot
    Elkies28.K28Q001.datum241.exponent Elkies28.K28Q001.datum242.exponent Elkies28.K28Q001.datum243.exponent
    Elkies28.K28Q001.datum241.root Elkies28.K28Q001.datum242.root Elkies28.K28Q001.datum243.root
    18058 18059 18060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum241 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum241 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum241 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum242 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum242 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum242 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum243 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum243 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum243 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136670) =
      [(18058, 2), (18059, 2), (18060, 2)])

/-- Fully split scalar CSR row 136671, above 200639. -/
theorem row_136671 : ordinaryPi (FullData.A.row (136671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 200639) := ⟨Elkies28.K28Q001.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136671 : Fin 149155) 200639
    Elkies28.K28Q001.datum254.translatedRoot Elkies28.K28Q001.datum255.translatedRoot Elkies28.K28Q001.datum256.translatedRoot
    Elkies28.K28Q001.datum254.exponent Elkies28.K28Q001.datum255.exponent Elkies28.K28Q001.datum256.exponent
    Elkies28.K28Q001.datum254.root Elkies28.K28Q001.datum255.root Elkies28.K28Q001.datum256.root
    18071 18072 18073
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum254 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum254 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum254 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum255 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum255 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum255 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum256 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum256 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum256 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18073, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136671) =
      [(18071, 2), (18072, 2), (18073, 2)])

/-- Fully split scalar CSR row 136672, above 200689. -/
theorem row_136672 : ordinaryPi (FullData.A.row (136672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 200689) := ⟨Elkies28.K28Q001.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136672 : Fin 149155) 200689
    Elkies28.K28Q001.datum259.translatedRoot Elkies28.K28Q001.datum260.translatedRoot Elkies28.K28Q001.datum261.translatedRoot
    Elkies28.K28Q001.datum259.exponent Elkies28.K28Q001.datum260.exponent Elkies28.K28Q001.datum261.exponent
    Elkies28.K28Q001.datum259.root Elkies28.K28Q001.datum260.root Elkies28.K28Q001.datum261.root
    18076 18077 18078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum259 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum259 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum259 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum260 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum260 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum260 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum261 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum261 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136672) =
      [(18076, 2), (18077, 2), (18078, 2)])

/-- Fully split scalar CSR row 136673, above 200699. -/
theorem row_136673 : ordinaryPi (FullData.A.row (136673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 200699) := ⟨Elkies28.K28Q001.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136673 : Fin 149155) 200699
    Elkies28.K28Q001.datum262.translatedRoot Elkies28.K28Q001.datum263.translatedRoot Elkies28.K28Q001.datum264.translatedRoot
    Elkies28.K28Q001.datum262.exponent Elkies28.K28Q001.datum263.exponent Elkies28.K28Q001.datum264.exponent
    Elkies28.K28Q001.datum262.root Elkies28.K28Q001.datum263.root Elkies28.K28Q001.datum264.root
    18079 18080 18081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum262 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum262 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum262 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum263 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum263 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum264 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum264 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136673) =
      [(18079, 2), (18080, 2), (18081, 2)])

/-- Fully split scalar CSR row 136674, above 200723. -/
theorem row_136674 : ordinaryPi (FullData.A.row (136674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 200723) := ⟨Elkies28.K28Q001.datum265.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136674 : Fin 149155) 200723
    Elkies28.K28Q001.datum265.translatedRoot Elkies28.K28Q001.datum266.translatedRoot Elkies28.K28Q001.datum267.translatedRoot
    Elkies28.K28Q001.datum265.exponent Elkies28.K28Q001.datum266.exponent Elkies28.K28Q001.datum267.exponent
    Elkies28.K28Q001.datum265.root Elkies28.K28Q001.datum266.root Elkies28.K28Q001.datum267.root
    18082 18083 18084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum265 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum265 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum266 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum266 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum267 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum267 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum267 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136674) =
      [(18082, 2), (18083, 2), (18084, 2)])

/-- Fully split scalar CSR row 136675, above 200869. -/
theorem row_136675 : ordinaryPi (FullData.A.row (136675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 200869) := ⟨Elkies28.K28Q001.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136675 : Fin 149155) 200869
    Elkies28.K28Q001.datum274.translatedRoot Elkies28.K28Q001.datum275.translatedRoot Elkies28.K28Q001.datum276.translatedRoot
    Elkies28.K28Q001.datum274.exponent Elkies28.K28Q001.datum275.exponent Elkies28.K28Q001.datum276.exponent
    Elkies28.K28Q001.datum274.root Elkies28.K28Q001.datum275.root Elkies28.K28Q001.datum276.root
    18091 18092 18093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum274 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum274 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum274 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum275 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum275 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum275 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum276 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum276 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136675) =
      [(18091, 2), (18092, 2), (18093, 2)])

/-- Fully split scalar CSR row 136676, above 201007. -/
theorem row_136676 : ordinaryPi (FullData.A.row (136676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 201007) := ⟨Elkies28.K28Q001.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136676 : Fin 149155) 201007
    Elkies28.K28Q001.datum282.translatedRoot Elkies28.K28Q001.datum283.translatedRoot Elkies28.K28Q001.datum284.translatedRoot
    Elkies28.K28Q001.datum282.exponent Elkies28.K28Q001.datum283.exponent Elkies28.K28Q001.datum284.exponent
    Elkies28.K28Q001.datum282.root Elkies28.K28Q001.datum283.root Elkies28.K28Q001.datum284.root
    18099 18100 18101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum282 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum282 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum282 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum283 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum283 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum283 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum284 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum284 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum284 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136676) =
      [(18099, 2), (18100, 2), (18101, 2)])

/-- Fully split scalar CSR row 136677, above 201031. -/
theorem row_136677 : ordinaryPi (FullData.A.row (136677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 201031) := ⟨Elkies28.K28Q001.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136677 : Fin 149155) 201031
    Elkies28.K28Q001.datum285.translatedRoot Elkies28.K28Q001.datum286.translatedRoot Elkies28.K28Q001.datum287.translatedRoot
    Elkies28.K28Q001.datum285.exponent Elkies28.K28Q001.datum286.exponent Elkies28.K28Q001.datum287.exponent
    Elkies28.K28Q001.datum285.root Elkies28.K28Q001.datum286.root Elkies28.K28Q001.datum287.root
    18102 18103 18104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum285 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum285 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum285 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum286 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum286 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum286 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum287 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum287 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum287 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136677) =
      [(18102, 2), (18103, 2), (18104, 2)])

/-- Fully split scalar CSR row 136678, above 201049. -/
theorem row_136678 : ordinaryPi (FullData.A.row (136678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 201049) := ⟨Elkies28.K28Q001.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136678 : Fin 149155) 201049
    Elkies28.K28Q001.datum288.translatedRoot Elkies28.K28Q001.datum289.translatedRoot Elkies28.K28Q001.datum290.translatedRoot
    Elkies28.K28Q001.datum288.exponent Elkies28.K28Q001.datum289.exponent Elkies28.K28Q001.datum290.exponent
    Elkies28.K28Q001.datum288.root Elkies28.K28Q001.datum289.root Elkies28.K28Q001.datum290.root
    18105 18106 18107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum288 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum288 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum288 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum289 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum289 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum290 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum290 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136678) =
      [(18105, 2), (18106, 2), (18107, 2)])

/-- Fully split scalar CSR row 136679, above 201247. -/
theorem row_136679 : ordinaryPi (FullData.A.row (136679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 201247) := ⟨Elkies28.K28Q001.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136679 : Fin 149155) 201247
    Elkies28.K28Q001.datum300.translatedRoot Elkies28.K28Q001.datum301.translatedRoot Elkies28.K28Q001.datum302.translatedRoot
    Elkies28.K28Q001.datum300.exponent Elkies28.K28Q001.datum301.exponent Elkies28.K28Q001.datum302.exponent
    Elkies28.K28Q001.datum300.root Elkies28.K28Q001.datum301.root Elkies28.K28Q001.datum302.root
    18117 18118 18119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum300 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum300 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum301 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum301 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum301 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum302 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum302 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136679) =
      [(18117, 2), (18118, 2), (18119, 2)])

/-- Fully split scalar CSR row 136680, above 201251. -/
theorem row_136680 : ordinaryPi (FullData.A.row (136680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 201251) := ⟨Elkies28.K28Q001.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136680 : Fin 149155) 201251
    Elkies28.K28Q001.datum303.translatedRoot Elkies28.K28Q001.datum304.translatedRoot Elkies28.K28Q001.datum305.translatedRoot
    Elkies28.K28Q001.datum303.exponent Elkies28.K28Q001.datum304.exponent Elkies28.K28Q001.datum305.exponent
    Elkies28.K28Q001.datum303.root Elkies28.K28Q001.datum304.root Elkies28.K28Q001.datum305.root
    18120 18121 18122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum303 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum303 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum303 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum304 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum304 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum304 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum305 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum305 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136680) =
      [(18120, 2), (18121, 2), (18122, 2)])

/-- Fully split scalar CSR row 136681, above 201281. -/
theorem row_136681 : ordinaryPi (FullData.A.row (136681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 201281) := ⟨Elkies28.K28Q001.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136681 : Fin 149155) 201281
    Elkies28.K28Q001.datum306.translatedRoot Elkies28.K28Q001.datum307.translatedRoot Elkies28.K28Q001.datum308.translatedRoot
    Elkies28.K28Q001.datum306.exponent Elkies28.K28Q001.datum307.exponent Elkies28.K28Q001.datum308.exponent
    Elkies28.K28Q001.datum306.root Elkies28.K28Q001.datum307.root Elkies28.K28Q001.datum308.root
    18123 18124 18125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum306 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum306 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum307 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum307 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum308 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum308 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum308 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136681) =
      [(18123, 2), (18124, 2), (18125, 2)])

/-- Fully split scalar CSR row 136682, above 201653. -/
theorem row_136682 : ordinaryPi (FullData.A.row (136682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 201653) := ⟨Elkies28.K28Q001.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136682 : Fin 149155) 201653
    Elkies28.K28Q001.datum323.translatedRoot Elkies28.K28Q001.datum324.translatedRoot Elkies28.K28Q001.datum325.translatedRoot
    Elkies28.K28Q001.datum323.exponent Elkies28.K28Q001.datum324.exponent Elkies28.K28Q001.datum325.exponent
    Elkies28.K28Q001.datum323.root Elkies28.K28Q001.datum324.root Elkies28.K28Q001.datum325.root
    18140 18141 18142
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum323 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum323 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum323 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum324 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum324 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum324 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum325 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum325 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum325 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18142, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136682) =
      [(18140, 2), (18141, 2), (18142, 2)])

/-- Fully split scalar CSR row 136683, above 201769. -/
theorem row_136683 : ordinaryPi (FullData.A.row (136683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 201769) := ⟨Elkies28.K28Q001.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136683 : Fin 149155) 201769
    Elkies28.K28Q001.datum331.translatedRoot Elkies28.K28Q001.datum332.translatedRoot Elkies28.K28Q001.datum333.translatedRoot
    Elkies28.K28Q001.datum331.exponent Elkies28.K28Q001.datum332.exponent Elkies28.K28Q001.datum333.exponent
    Elkies28.K28Q001.datum331.root Elkies28.K28Q001.datum332.root Elkies28.K28Q001.datum333.root
    18148 18149 18150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum331 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum331 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum331 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum332 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum332 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum332 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum333 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum333 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum333 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136683) =
      [(18148, 2), (18149, 2), (18150, 2)])

/-- Fully split scalar CSR row 136684, above 201781. -/
theorem row_136684 : ordinaryPi (FullData.A.row (136684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 201781) := ⟨Elkies28.K28Q001.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136684 : Fin 149155) 201781
    Elkies28.K28Q001.datum334.translatedRoot Elkies28.K28Q001.datum335.translatedRoot Elkies28.K28Q001.datum336.translatedRoot
    Elkies28.K28Q001.datum334.exponent Elkies28.K28Q001.datum335.exponent Elkies28.K28Q001.datum336.exponent
    Elkies28.K28Q001.datum334.root Elkies28.K28Q001.datum335.root Elkies28.K28Q001.datum336.root
    18151 18152 18153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum334 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum334 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum334 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum335 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum335 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum335 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum336 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum336 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum336 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136684) =
      [(18151, 2), (18152, 2), (18153, 2)])

/-- Fully split scalar CSR row 136685, above 201823. -/
theorem row_136685 : ordinaryPi (FullData.A.row (136685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 201823) := ⟨Elkies28.K28Q001.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136685 : Fin 149155) 201823
    Elkies28.K28Q001.datum340.translatedRoot Elkies28.K28Q001.datum341.translatedRoot Elkies28.K28Q001.datum342.translatedRoot
    Elkies28.K28Q001.datum340.exponent Elkies28.K28Q001.datum341.exponent Elkies28.K28Q001.datum342.exponent
    Elkies28.K28Q001.datum340.root Elkies28.K28Q001.datum341.root Elkies28.K28Q001.datum342.root
    18157 18158 18159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum340 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum340 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum341 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum341 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum341 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum342 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum342 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum342 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136685) =
      [(18157, 2), (18158, 2), (18159, 2)])

/-- Fully split scalar CSR row 136686, above 201833. -/
theorem row_136686 : ordinaryPi (FullData.A.row (136686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 201833) := ⟨Elkies28.K28Q001.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136686 : Fin 149155) 201833
    Elkies28.K28Q001.datum344.translatedRoot Elkies28.K28Q001.datum345.translatedRoot Elkies28.K28Q001.datum346.translatedRoot
    Elkies28.K28Q001.datum344.exponent Elkies28.K28Q001.datum345.exponent Elkies28.K28Q001.datum346.exponent
    Elkies28.K28Q001.datum344.root Elkies28.K28Q001.datum345.root Elkies28.K28Q001.datum346.root
    18161 18162 18163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum344 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum344 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum345 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum345 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum345 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum346 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum346 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum346 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136686) =
      [(18161, 2), (18162, 2), (18163, 2)])

/-- Fully split scalar CSR row 136687, above 201937. -/
theorem row_136687 : ordinaryPi (FullData.A.row (136687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 201937) := ⟨Elkies28.K28Q001.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136687 : Fin 149155) 201937
    Elkies28.K28Q001.datum352.translatedRoot Elkies28.K28Q001.datum353.translatedRoot Elkies28.K28Q001.datum354.translatedRoot
    Elkies28.K28Q001.datum352.exponent Elkies28.K28Q001.datum353.exponent Elkies28.K28Q001.datum354.exponent
    Elkies28.K28Q001.datum352.root Elkies28.K28Q001.datum353.root Elkies28.K28Q001.datum354.root
    18169 18170 18171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum352 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum352 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum352 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum353 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum353 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum353 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum354 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum354 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum354 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136687) =
      [(18169, 2), (18170, 2), (18171, 2)])

/-- Fully split scalar CSR row 136688, above 202087. -/
theorem row_136688 : ordinaryPi (FullData.A.row (136688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 202087) := ⟨Elkies28.K28Q001.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136688 : Fin 149155) 202087
    Elkies28.K28Q001.datum364.translatedRoot Elkies28.K28Q001.datum365.translatedRoot Elkies28.K28Q001.datum366.translatedRoot
    Elkies28.K28Q001.datum364.exponent Elkies28.K28Q001.datum365.exponent Elkies28.K28Q001.datum366.exponent
    Elkies28.K28Q001.datum364.root Elkies28.K28Q001.datum365.root Elkies28.K28Q001.datum366.root
    18181 18182 18183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum364 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum364 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum364 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum365 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum365 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum365 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum366 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum366 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum366 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136688) =
      [(18181, 2), (18182, 2), (18183, 2)])

/-- Fully split scalar CSR row 136689, above 202219. -/
theorem row_136689 : ordinaryPi (FullData.A.row (136689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 202219) := ⟨Elkies28.K28Q001.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136689 : Fin 149155) 202219
    Elkies28.K28Q001.datum372.translatedRoot Elkies28.K28Q001.datum373.translatedRoot Elkies28.K28Q001.datum374.translatedRoot
    Elkies28.K28Q001.datum372.exponent Elkies28.K28Q001.datum373.exponent Elkies28.K28Q001.datum374.exponent
    Elkies28.K28Q001.datum372.root Elkies28.K28Q001.datum373.root Elkies28.K28Q001.datum374.root
    18189 18190 18191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum372 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum372 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum372 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum373 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum373 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum373 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum374 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum374 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum374 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136689) =
      [(18189, 2), (18190, 2), (18191, 2)])

/-- Fully split scalar CSR row 136690, above 202289. -/
theorem row_136690 : ordinaryPi (FullData.A.row (136690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 202289) := ⟨Elkies28.K28Q001.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136690 : Fin 149155) 202289
    Elkies28.K28Q001.datum378.translatedRoot Elkies28.K28Q001.datum379.translatedRoot Elkies28.K28Q001.datum380.translatedRoot
    Elkies28.K28Q001.datum378.exponent Elkies28.K28Q001.datum379.exponent Elkies28.K28Q001.datum380.exponent
    Elkies28.K28Q001.datum378.root Elkies28.K28Q001.datum379.root Elkies28.K28Q001.datum380.root
    18195 18196 18197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum378 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum378 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum378 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum379 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum379 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum379 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum380 ∈ Elkies28.K28C090.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum380 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum380 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136690) =
      [(18195, 2), (18196, 2), (18197, 2)])

/-- Fully split scalar CSR row 136691, above 202327. -/
theorem row_136691 : ordinaryPi (FullData.A.row (136691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 202327) := ⟨Elkies28.K28Q001.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136691 : Fin 149155) 202327
    Elkies28.K28Q001.datum383.translatedRoot Elkies28.K28Q001.datum384.translatedRoot Elkies28.K28Q001.datum385.translatedRoot
    Elkies28.K28Q001.datum383.exponent Elkies28.K28Q001.datum384.exponent Elkies28.K28Q001.datum385.exponent
    Elkies28.K28Q001.datum383.root Elkies28.K28Q001.datum384.root Elkies28.K28Q001.datum385.root
    18200 18201 18202
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum383 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum383 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum383 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum384 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum384 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum384 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum385 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum385 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum385 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18202, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136691) =
      [(18200, 2), (18201, 2), (18202, 2)])

/-- Fully split scalar CSR row 136692, above 202339. -/
theorem row_136692 : ordinaryPi (FullData.A.row (136692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 202339) := ⟨Elkies28.K28Q001.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136692 : Fin 149155) 202339
    Elkies28.K28Q001.datum386.translatedRoot Elkies28.K28Q001.datum387.translatedRoot Elkies28.K28Q001.datum388.translatedRoot
    Elkies28.K28Q001.datum386.exponent Elkies28.K28Q001.datum387.exponent Elkies28.K28Q001.datum388.exponent
    Elkies28.K28Q001.datum386.root Elkies28.K28Q001.datum387.root Elkies28.K28Q001.datum388.root
    18203 18204 18205
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum386 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum386 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum386 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum387 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum387 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum387 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum388 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum388 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum388 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18205, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136692) =
      [(18203, 2), (18204, 2), (18205, 2)])

/-- Fully split scalar CSR row 136693, above 202381. -/
theorem row_136693 : ordinaryPi (FullData.A.row (136693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 202381) := ⟨Elkies28.K28Q001.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136693 : Fin 149155) 202381
    Elkies28.K28Q001.datum391.translatedRoot Elkies28.K28Q001.datum392.translatedRoot Elkies28.K28Q001.datum393.translatedRoot
    Elkies28.K28Q001.datum391.exponent Elkies28.K28Q001.datum392.exponent Elkies28.K28Q001.datum393.exponent
    Elkies28.K28Q001.datum391.root Elkies28.K28Q001.datum392.root Elkies28.K28Q001.datum393.root
    18208 18209 18210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum391 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum391 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum391 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum392 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum392 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum392 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum393 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum393 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum393 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136693) =
      [(18208, 2), (18209, 2), (18210, 2)])

/-- Fully split scalar CSR row 136694, above 202637. -/
theorem row_136694 : ordinaryPi (FullData.A.row (136694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 202637) := ⟨Elkies28.K28Q002.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136694 : Fin 149155) 202637
    Elkies28.K28Q002.datum004.translatedRoot Elkies28.K28Q002.datum005.translatedRoot Elkies28.K28Q002.datum006.translatedRoot
    Elkies28.K28Q002.datum004.exponent Elkies28.K28Q002.datum005.exponent Elkies28.K28Q002.datum006.exponent
    Elkies28.K28Q002.datum004.root Elkies28.K28Q002.datum005.root Elkies28.K28Q002.datum006.root
    18221 18222 18223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum004 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum004 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum005 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum005 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum006 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum006 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136694) =
      [(18221, 2), (18222, 2), (18223, 2)])

/-- Fully split scalar CSR row 136695, above 202717. -/
theorem row_136695 : ordinaryPi (FullData.A.row (136695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 202717) := ⟨Elkies28.K28Q002.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136695 : Fin 149155) 202717
    Elkies28.K28Q002.datum011.translatedRoot Elkies28.K28Q002.datum012.translatedRoot Elkies28.K28Q002.datum013.translatedRoot
    Elkies28.K28Q002.datum011.exponent Elkies28.K28Q002.datum012.exponent Elkies28.K28Q002.datum013.exponent
    Elkies28.K28Q002.datum011.root Elkies28.K28Q002.datum012.root Elkies28.K28Q002.datum013.root
    18228 18229 18230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum011 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum011 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum012 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum012 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum013 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum013 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136695) =
      [(18228, 2), (18229, 2), (18230, 2)])

/-- Fully split scalar CSR row 136696, above 202877. -/
theorem row_136696 : ordinaryPi (FullData.A.row (136696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 202877) := ⟨Elkies28.K28Q002.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136696 : Fin 149155) 202877
    Elkies28.K28Q002.datum021.translatedRoot Elkies28.K28Q002.datum022.translatedRoot Elkies28.K28Q002.datum023.translatedRoot
    Elkies28.K28Q002.datum021.exponent Elkies28.K28Q002.datum022.exponent Elkies28.K28Q002.datum023.exponent
    Elkies28.K28Q002.datum021.root Elkies28.K28Q002.datum022.root Elkies28.K28Q002.datum023.root
    18238 18239 18240
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum021 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum021 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum022 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum022 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum023 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum023 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18240, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136696) =
      [(18238, 2), (18239, 2), (18240, 2)])

/-- Fully split scalar CSR row 136697, above 202931. -/
theorem row_136697 : ordinaryPi (FullData.A.row (136697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 202931) := ⟨Elkies28.K28Q002.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136697 : Fin 149155) 202931
    Elkies28.K28Q002.datum027.translatedRoot Elkies28.K28Q002.datum028.translatedRoot Elkies28.K28Q002.datum029.translatedRoot
    Elkies28.K28Q002.datum027.exponent Elkies28.K28Q002.datum028.exponent Elkies28.K28Q002.datum029.exponent
    Elkies28.K28Q002.datum027.root Elkies28.K28Q002.datum028.root Elkies28.K28Q002.datum029.root
    18244 18245 18246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum027 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum027 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum028 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum028 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum029 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum029 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136697) =
      [(18244, 2), (18245, 2), (18246, 2)])

/-- Fully split scalar CSR row 136698, above 202967. -/
theorem row_136698 : ordinaryPi (FullData.A.row (136698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 202967) := ⟨Elkies28.K28Q002.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136698 : Fin 149155) 202967
    Elkies28.K28Q002.datum030.translatedRoot Elkies28.K28Q002.datum031.translatedRoot Elkies28.K28Q002.datum032.translatedRoot
    Elkies28.K28Q002.datum030.exponent Elkies28.K28Q002.datum031.exponent Elkies28.K28Q002.datum032.exponent
    Elkies28.K28Q002.datum030.root Elkies28.K28Q002.datum031.root Elkies28.K28Q002.datum032.root
    18247 18248 18249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum030 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum030 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum031 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum031 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum032 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum032 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136698) =
      [(18247, 2), (18248, 2), (18249, 2)])

/-- Fully split scalar CSR row 136699, above 202973. -/
theorem row_136699 : ordinaryPi (FullData.A.row (136699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 202973) := ⟨Elkies28.K28Q002.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136699 : Fin 149155) 202973
    Elkies28.K28Q002.datum033.translatedRoot Elkies28.K28Q002.datum034.translatedRoot Elkies28.K28Q002.datum035.translatedRoot
    Elkies28.K28Q002.datum033.exponent Elkies28.K28Q002.datum034.exponent Elkies28.K28Q002.datum035.exponent
    Elkies28.K28Q002.datum033.root Elkies28.K28Q002.datum034.root Elkies28.K28Q002.datum035.root
    18250 18251 18252
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum033 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum033 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum034 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum034 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum035 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum035 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18252, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136699) =
      [(18250, 2), (18251, 2), (18252, 2)])

/-- Fully split scalar CSR row 136700, above 203213. -/
theorem row_136700 : ordinaryPi (FullData.A.row (136700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203213) := ⟨Elkies28.K28Q002.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136700 : Fin 149155) 203213
    Elkies28.K28Q002.datum046.translatedRoot Elkies28.K28Q002.datum047.translatedRoot Elkies28.K28Q002.datum048.translatedRoot
    Elkies28.K28Q002.datum046.exponent Elkies28.K28Q002.datum047.exponent Elkies28.K28Q002.datum048.exponent
    Elkies28.K28Q002.datum046.root Elkies28.K28Q002.datum047.root Elkies28.K28Q002.datum048.root
    18263 18264 18265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum046 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum046 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum047 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum047 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum048 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum048 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136700) =
      [(18263, 2), (18264, 2), (18265, 2)])

/-- Fully split scalar CSR row 136701, above 203321. -/
theorem row_136701 : ordinaryPi (FullData.A.row (136701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203321) := ⟨Elkies28.K28Q002.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136701 : Fin 149155) 203321
    Elkies28.K28Q002.datum054.translatedRoot Elkies28.K28Q002.datum055.translatedRoot Elkies28.K28Q002.datum056.translatedRoot
    Elkies28.K28Q002.datum054.exponent Elkies28.K28Q002.datum055.exponent Elkies28.K28Q002.datum056.exponent
    Elkies28.K28Q002.datum054.root Elkies28.K28Q002.datum055.root Elkies28.K28Q002.datum056.root
    18271 18272 18273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum054 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum054 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum055 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum055 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum056 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum056 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136701) =
      [(18271, 2), (18272, 2), (18273, 2)])

/-- Fully split scalar CSR row 136702, above 203387. -/
theorem row_136702 : ordinaryPi (FullData.A.row (136702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203387) := ⟨Elkies28.K28Q002.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136702 : Fin 149155) 203387
    Elkies28.K28Q002.datum064.translatedRoot Elkies28.K28Q002.datum065.translatedRoot Elkies28.K28Q002.datum066.translatedRoot
    Elkies28.K28Q002.datum064.exponent Elkies28.K28Q002.datum065.exponent Elkies28.K28Q002.datum066.exponent
    Elkies28.K28Q002.datum064.root Elkies28.K28Q002.datum065.root Elkies28.K28Q002.datum066.root
    18281 18282 18283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum064 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum064 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum065 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum065 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum066 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum066 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136702) =
      [(18281, 2), (18282, 2), (18283, 2)])

/-- Fully split scalar CSR row 136703, above 203431. -/
theorem row_136703 : ordinaryPi (FullData.A.row (136703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203431) := ⟨Elkies28.K28Q002.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136703 : Fin 149155) 203431
    Elkies28.K28Q002.datum068.translatedRoot Elkies28.K28Q002.datum069.translatedRoot Elkies28.K28Q002.datum070.translatedRoot
    Elkies28.K28Q002.datum068.exponent Elkies28.K28Q002.datum069.exponent Elkies28.K28Q002.datum070.exponent
    Elkies28.K28Q002.datum068.root Elkies28.K28Q002.datum069.root Elkies28.K28Q002.datum070.root
    18285 18286 18287
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum068 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum068 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum069 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum069 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum070 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum070 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18287, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136703) =
      [(18285, 2), (18286, 2), (18287, 2)])

/-- Fully split scalar CSR row 136704, above 203549. -/
theorem row_136704 : ordinaryPi (FullData.A.row (136704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203549) := ⟨Elkies28.K28Q002.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136704 : Fin 149155) 203549
    Elkies28.K28Q002.datum072.translatedRoot Elkies28.K28Q002.datum073.translatedRoot Elkies28.K28Q002.datum074.translatedRoot
    Elkies28.K28Q002.datum072.exponent Elkies28.K28Q002.datum073.exponent Elkies28.K28Q002.datum074.exponent
    Elkies28.K28Q002.datum072.root Elkies28.K28Q002.datum073.root Elkies28.K28Q002.datum074.root
    18289 18290 18291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum072 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum072 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum073 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum073 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum074 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum074 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136704) =
      [(18289, 2), (18290, 2), (18291, 2)])

/-- Fully split scalar CSR row 136705, above 203657. -/
theorem row_136705 : ordinaryPi (FullData.A.row (136705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203657) := ⟨Elkies28.K28Q002.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136705 : Fin 149155) 203657
    Elkies28.K28Q002.datum082.translatedRoot Elkies28.K28Q002.datum083.translatedRoot Elkies28.K28Q002.datum084.translatedRoot
    Elkies28.K28Q002.datum082.exponent Elkies28.K28Q002.datum083.exponent Elkies28.K28Q002.datum084.exponent
    Elkies28.K28Q002.datum082.root Elkies28.K28Q002.datum083.root Elkies28.K28Q002.datum084.root
    18299 18300 18301
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum082 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum082 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum083 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum083 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum084 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum084 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18301, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136705) =
      [(18299, 2), (18300, 2), (18301, 2)])

/-- Fully split scalar CSR row 136706, above 203659. -/
theorem row_136706 : ordinaryPi (FullData.A.row (136706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203659) := ⟨Elkies28.K28Q002.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136706 : Fin 149155) 203659
    Elkies28.K28Q002.datum085.translatedRoot Elkies28.K28Q002.datum086.translatedRoot Elkies28.K28Q002.datum087.translatedRoot
    Elkies28.K28Q002.datum085.exponent Elkies28.K28Q002.datum086.exponent Elkies28.K28Q002.datum087.exponent
    Elkies28.K28Q002.datum085.root Elkies28.K28Q002.datum086.root Elkies28.K28Q002.datum087.root
    18302 18303 18304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum085 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum085 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum086 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum086 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum087 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum087 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum087 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136706) =
      [(18302, 2), (18303, 2), (18304, 2)])

/-- Fully split scalar CSR row 136707, above 203843. -/
theorem row_136707 : ordinaryPi (FullData.A.row (136707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203843) := ⟨Elkies28.K28Q002.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136707 : Fin 149155) 203843
    Elkies28.K28Q002.datum095.translatedRoot Elkies28.K28Q002.datum096.translatedRoot Elkies28.K28Q002.datum097.translatedRoot
    Elkies28.K28Q002.datum095.exponent Elkies28.K28Q002.datum096.exponent Elkies28.K28Q002.datum097.exponent
    Elkies28.K28Q002.datum095.root Elkies28.K28Q002.datum096.root Elkies28.K28Q002.datum097.root
    18312 18313 18314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum095 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum095 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum096 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum096 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum097 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum097 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136707) =
      [(18312, 2), (18313, 2), (18314, 2)])

/-- Fully split scalar CSR row 136708, above 203857. -/
theorem row_136708 : ordinaryPi (FullData.A.row (136708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203857) := ⟨Elkies28.K28Q002.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136708 : Fin 149155) 203857
    Elkies28.K28Q002.datum098.translatedRoot Elkies28.K28Q002.datum099.translatedRoot Elkies28.K28Q002.datum100.translatedRoot
    Elkies28.K28Q002.datum098.exponent Elkies28.K28Q002.datum099.exponent Elkies28.K28Q002.datum100.exponent
    Elkies28.K28Q002.datum098.root Elkies28.K28Q002.datum099.root Elkies28.K28Q002.datum100.root
    18315 18316 18317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum098 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum098 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum099 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum099 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum100 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum100 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136708) =
      [(18315, 2), (18316, 2), (18317, 2)])

/-- Fully split scalar CSR row 136709, above 203909. -/
theorem row_136709 : ordinaryPi (FullData.A.row (136709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203909) := ⟨Elkies28.K28Q002.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136709 : Fin 149155) 203909
    Elkies28.K28Q002.datum103.translatedRoot Elkies28.K28Q002.datum104.translatedRoot Elkies28.K28Q002.datum105.translatedRoot
    Elkies28.K28Q002.datum103.exponent Elkies28.K28Q002.datum104.exponent Elkies28.K28Q002.datum105.exponent
    Elkies28.K28Q002.datum103.root Elkies28.K28Q002.datum104.root Elkies28.K28Q002.datum105.root
    18320 18321 18322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum103 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum103 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum104 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum104 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum105 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum105 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136709) =
      [(18320, 2), (18321, 2), (18322, 2)])

/-- Fully split scalar CSR row 136710, above 203921. -/
theorem row_136710 : ordinaryPi (FullData.A.row (136710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203921) := ⟨Elkies28.K28Q002.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136710 : Fin 149155) 203921
    Elkies28.K28Q002.datum106.translatedRoot Elkies28.K28Q002.datum107.translatedRoot Elkies28.K28Q002.datum108.translatedRoot
    Elkies28.K28Q002.datum106.exponent Elkies28.K28Q002.datum107.exponent Elkies28.K28Q002.datum108.exponent
    Elkies28.K28Q002.datum106.root Elkies28.K28Q002.datum107.root Elkies28.K28Q002.datum108.root
    18323 18324 18325
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum106 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum106 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum107 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum107 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum108 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum108 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18325, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136710) =
      [(18323, 2), (18324, 2), (18325, 2)])

/-- Fully split scalar CSR row 136711, above 203971. -/
theorem row_136711 : ordinaryPi (FullData.A.row (136711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203971) := ⟨Elkies28.K28Q002.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136711 : Fin 149155) 203971
    Elkies28.K28Q002.datum111.translatedRoot Elkies28.K28Q002.datum112.translatedRoot Elkies28.K28Q002.datum113.translatedRoot
    Elkies28.K28Q002.datum111.exponent Elkies28.K28Q002.datum112.exponent Elkies28.K28Q002.datum113.exponent
    Elkies28.K28Q002.datum111.root Elkies28.K28Q002.datum112.root Elkies28.K28Q002.datum113.root
    18328 18329 18330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum111 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum111 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum112 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum112 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum113 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum113 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136711) =
      [(18328, 2), (18329, 2), (18330, 2)])

/-- Fully split scalar CSR row 136712, above 203977. -/
theorem row_136712 : ordinaryPi (FullData.A.row (136712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 203977) := ⟨Elkies28.K28Q002.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136712 : Fin 149155) 203977
    Elkies28.K28Q002.datum114.translatedRoot Elkies28.K28Q002.datum115.translatedRoot Elkies28.K28Q002.datum116.translatedRoot
    Elkies28.K28Q002.datum114.exponent Elkies28.K28Q002.datum115.exponent Elkies28.K28Q002.datum116.exponent
    Elkies28.K28Q002.datum114.root Elkies28.K28Q002.datum115.root Elkies28.K28Q002.datum116.root
    18331 18332 18333
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum114 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum114 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum115 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum115 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum116 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum116 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18333, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136712) =
      [(18331, 2), (18332, 2), (18333, 2)])

/-- Fully split scalar CSR row 136713, above 204133. -/
theorem row_136713 : ordinaryPi (FullData.A.row (136713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 204133) := ⟨Elkies28.K28Q002.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136713 : Fin 149155) 204133
    Elkies28.K28Q002.datum121.translatedRoot Elkies28.K28Q002.datum122.translatedRoot Elkies28.K28Q002.datum123.translatedRoot
    Elkies28.K28Q002.datum121.exponent Elkies28.K28Q002.datum122.exponent Elkies28.K28Q002.datum123.exponent
    Elkies28.K28Q002.datum121.root Elkies28.K28Q002.datum122.root Elkies28.K28Q002.datum123.root
    18338 18339 18340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum121 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum121 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum121 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum122 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum122 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum122 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum123 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum123 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum123 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136713) =
      [(18338, 2), (18339, 2), (18340, 2)])

/-- Fully split scalar CSR row 136714, above 204359. -/
theorem row_136714 : ordinaryPi (FullData.A.row (136714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 204359) := ⟨Elkies28.K28Q002.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136714 : Fin 149155) 204359
    Elkies28.K28Q002.datum133.translatedRoot Elkies28.K28Q002.datum134.translatedRoot Elkies28.K28Q002.datum135.translatedRoot
    Elkies28.K28Q002.datum133.exponent Elkies28.K28Q002.datum134.exponent Elkies28.K28Q002.datum135.exponent
    Elkies28.K28Q002.datum133.root Elkies28.K28Q002.datum134.root Elkies28.K28Q002.datum135.root
    18350 18351 18352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum133 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum133 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum134 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum134 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum135 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum135 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136714) =
      [(18350, 2), (18351, 2), (18352, 2)])

/-- Fully split scalar CSR row 136715, above 204361. -/
theorem row_136715 : ordinaryPi (FullData.A.row (136715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 204361) := ⟨Elkies28.K28Q002.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136715 : Fin 149155) 204361
    Elkies28.K28Q002.datum136.translatedRoot Elkies28.K28Q002.datum137.translatedRoot Elkies28.K28Q002.datum138.translatedRoot
    Elkies28.K28Q002.datum136.exponent Elkies28.K28Q002.datum137.exponent Elkies28.K28Q002.datum138.exponent
    Elkies28.K28Q002.datum136.root Elkies28.K28Q002.datum137.root Elkies28.K28Q002.datum138.root
    18353 18354 18355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum136 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum136 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum137 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum137 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum138 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum138 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136715) =
      [(18353, 2), (18354, 2), (18355, 2)])

/-- Fully split scalar CSR row 136716, above 204377. -/
theorem row_136716 : ordinaryPi (FullData.A.row (136716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 204377) := ⟨Elkies28.K28Q002.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136716 : Fin 149155) 204377
    Elkies28.K28Q002.datum140.translatedRoot Elkies28.K28Q002.datum141.translatedRoot Elkies28.K28Q002.datum142.translatedRoot
    Elkies28.K28Q002.datum140.exponent Elkies28.K28Q002.datum141.exponent Elkies28.K28Q002.datum142.exponent
    Elkies28.K28Q002.datum140.root Elkies28.K28Q002.datum141.root Elkies28.K28Q002.datum142.root
    18357 18358 18359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum140 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum140 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum141 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum141 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum142 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum142 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136716) =
      [(18357, 2), (18358, 2), (18359, 2)])

/-- Fully split scalar CSR row 136717, above 204509. -/
theorem row_136717 : ordinaryPi (FullData.A.row (136717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 204509) := ⟨Elkies28.K28Q002.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136717 : Fin 149155) 204509
    Elkies28.K28Q002.datum150.translatedRoot Elkies28.K28Q002.datum151.translatedRoot Elkies28.K28Q002.datum152.translatedRoot
    Elkies28.K28Q002.datum150.exponent Elkies28.K28Q002.datum151.exponent Elkies28.K28Q002.datum152.exponent
    Elkies28.K28Q002.datum150.root Elkies28.K28Q002.datum151.root Elkies28.K28Q002.datum152.root
    18367 18368 18369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum150 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum150 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum151 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum151 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum152 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum152 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136717) =
      [(18367, 2), (18368, 2), (18369, 2)])

/-- Fully split scalar CSR row 136718, above 204517. -/
theorem row_136718 : ordinaryPi (FullData.A.row (136718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 204517) := ⟨Elkies28.K28Q002.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136718 : Fin 149155) 204517
    Elkies28.K28Q002.datum153.translatedRoot Elkies28.K28Q002.datum154.translatedRoot Elkies28.K28Q002.datum155.translatedRoot
    Elkies28.K28Q002.datum153.exponent Elkies28.K28Q002.datum154.exponent Elkies28.K28Q002.datum155.exponent
    Elkies28.K28Q002.datum153.root Elkies28.K28Q002.datum154.root Elkies28.K28Q002.datum155.root
    18370 18371 18372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum153 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum153 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum154 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum154 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum155 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum155 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136718) =
      [(18370, 2), (18371, 2), (18372, 2)])

/-- Fully split scalar CSR row 136719, above 204587. -/
theorem row_136719 : ordinaryPi (FullData.A.row (136719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 204587) := ⟨Elkies28.K28Q002.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136719 : Fin 149155) 204587
    Elkies28.K28Q002.datum158.translatedRoot Elkies28.K28Q002.datum159.translatedRoot Elkies28.K28Q002.datum160.translatedRoot
    Elkies28.K28Q002.datum158.exponent Elkies28.K28Q002.datum159.exponent Elkies28.K28Q002.datum160.exponent
    Elkies28.K28Q002.datum158.root Elkies28.K28Q002.datum159.root Elkies28.K28Q002.datum160.root
    18375 18376 18377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum158 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum158 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum159 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum159 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum160 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum160 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136719) =
      [(18375, 2), (18376, 2), (18377, 2)])

/-- Fully split scalar CSR row 136720, above 204601. -/
theorem row_136720 : ordinaryPi (FullData.A.row (136720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 204601) := ⟨Elkies28.K28Q002.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136720 : Fin 149155) 204601
    Elkies28.K28Q002.datum162.translatedRoot Elkies28.K28Q002.datum163.translatedRoot Elkies28.K28Q002.datum164.translatedRoot
    Elkies28.K28Q002.datum162.exponent Elkies28.K28Q002.datum163.exponent Elkies28.K28Q002.datum164.exponent
    Elkies28.K28Q002.datum162.root Elkies28.K28Q002.datum163.root Elkies28.K28Q002.datum164.root
    18379 18380 18381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum162 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum162 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum163 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum163 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum164 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum164 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136720) =
      [(18379, 2), (18380, 2), (18381, 2)])

/-- Fully split scalar CSR row 136721, above 204667. -/
theorem row_136721 : ordinaryPi (FullData.A.row (136721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 204667) := ⟨Elkies28.K28Q002.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136721 : Fin 149155) 204667
    Elkies28.K28Q002.datum168.translatedRoot Elkies28.K28Q002.datum169.translatedRoot Elkies28.K28Q002.datum170.translatedRoot
    Elkies28.K28Q002.datum168.exponent Elkies28.K28Q002.datum169.exponent Elkies28.K28Q002.datum170.exponent
    Elkies28.K28Q002.datum168.root Elkies28.K28Q002.datum169.root Elkies28.K28Q002.datum170.root
    18385 18386 18387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum168 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum168 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum169 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum169 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum170 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum170 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136721) =
      [(18385, 2), (18386, 2), (18387, 2)])

/-- Fully split scalar CSR row 136722, above 204859. -/
theorem row_136722 : ordinaryPi (FullData.A.row (136722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 204859) := ⟨Elkies28.K28Q002.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136722 : Fin 149155) 204859
    Elkies28.K28Q002.datum180.translatedRoot Elkies28.K28Q002.datum181.translatedRoot Elkies28.K28Q002.datum182.translatedRoot
    Elkies28.K28Q002.datum180.exponent Elkies28.K28Q002.datum181.exponent Elkies28.K28Q002.datum182.exponent
    Elkies28.K28Q002.datum180.root Elkies28.K28Q002.datum181.root Elkies28.K28Q002.datum182.root
    18397 18398 18399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum180 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum180 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum180 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum181 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum181 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum182 ∈ Elkies28.K28C091.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum182 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136722) =
      [(18397, 2), (18398, 2), (18399, 2)])

/-- Fully split scalar CSR row 136723, above 204947. -/
theorem row_136723 : ordinaryPi (FullData.A.row (136723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 204947) := ⟨Elkies28.K28Q002.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136723 : Fin 149155) 204947
    Elkies28.K28Q002.datum186.translatedRoot Elkies28.K28Q002.datum187.translatedRoot Elkies28.K28Q002.datum188.translatedRoot
    Elkies28.K28Q002.datum186.exponent Elkies28.K28Q002.datum187.exponent Elkies28.K28Q002.datum188.exponent
    Elkies28.K28Q002.datum186.root Elkies28.K28Q002.datum187.root Elkies28.K28Q002.datum188.root
    18403 18404 18405
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum186 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum186 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum187 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum187 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum188 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum188 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18405, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136723) =
      [(18403, 2), (18404, 2), (18405, 2)])

/-- Fully split scalar CSR row 136724, above 205033. -/
theorem row_136724 : ordinaryPi (FullData.A.row (136724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205033) := ⟨Elkies28.K28Q002.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136724 : Fin 149155) 205033
    Elkies28.K28Q002.datum192.translatedRoot Elkies28.K28Q002.datum193.translatedRoot Elkies28.K28Q002.datum194.translatedRoot
    Elkies28.K28Q002.datum192.exponent Elkies28.K28Q002.datum193.exponent Elkies28.K28Q002.datum194.exponent
    Elkies28.K28Q002.datum192.root Elkies28.K28Q002.datum193.root Elkies28.K28Q002.datum194.root
    18409 18410 18411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum192 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum192 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum193 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum193 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum194 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum194 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136724) =
      [(18409, 2), (18410, 2), (18411, 2)])

/-- Fully split scalar CSR row 136725, above 205069. -/
theorem row_136725 : ordinaryPi (FullData.A.row (136725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205069) := ⟨Elkies28.K28Q002.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136725 : Fin 149155) 205069
    Elkies28.K28Q002.datum197.translatedRoot Elkies28.K28Q002.datum198.translatedRoot Elkies28.K28Q002.datum199.translatedRoot
    Elkies28.K28Q002.datum197.exponent Elkies28.K28Q002.datum198.exponent Elkies28.K28Q002.datum199.exponent
    Elkies28.K28Q002.datum197.root Elkies28.K28Q002.datum198.root Elkies28.K28Q002.datum199.root
    18414 18415 18416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum197 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum197 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum198 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum198 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum199 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum199 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136725) =
      [(18414, 2), (18415, 2), (18416, 2)])

/-- Fully split scalar CSR row 136726, above 205253. -/
theorem row_136726 : ordinaryPi (FullData.A.row (136726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205253) := ⟨Elkies28.K28Q002.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136726 : Fin 149155) 205253
    Elkies28.K28Q002.datum209.translatedRoot Elkies28.K28Q002.datum210.translatedRoot Elkies28.K28Q002.datum211.translatedRoot
    Elkies28.K28Q002.datum209.exponent Elkies28.K28Q002.datum210.exponent Elkies28.K28Q002.datum211.exponent
    Elkies28.K28Q002.datum209.root Elkies28.K28Q002.datum210.root Elkies28.K28Q002.datum211.root
    18426 18427 18428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum209 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum209 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum209 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum210 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum210 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum210 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum211 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum211 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum211 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136726) =
      [(18426, 2), (18427, 2), (18428, 2)])

/-- Fully split scalar CSR row 136727, above 205267. -/
theorem row_136727 : ordinaryPi (FullData.A.row (136727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205267) := ⟨Elkies28.K28Q002.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136727 : Fin 149155) 205267
    Elkies28.K28Q002.datum212.translatedRoot Elkies28.K28Q002.datum213.translatedRoot Elkies28.K28Q002.datum214.translatedRoot
    Elkies28.K28Q002.datum212.exponent Elkies28.K28Q002.datum213.exponent Elkies28.K28Q002.datum214.exponent
    Elkies28.K28Q002.datum212.root Elkies28.K28Q002.datum213.root Elkies28.K28Q002.datum214.root
    18429 18430 18431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum212 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum212 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum212 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum213 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum213 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum213 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum214 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum214 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum214 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136727) =
      [(18429, 2), (18430, 2), (18431, 2)])

/-- Fully split scalar CSR row 136728, above 205297. -/
theorem row_136728 : ordinaryPi (FullData.A.row (136728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205297) := ⟨Elkies28.K28Q002.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136728 : Fin 149155) 205297
    Elkies28.K28Q002.datum215.translatedRoot Elkies28.K28Q002.datum216.translatedRoot Elkies28.K28Q002.datum217.translatedRoot
    Elkies28.K28Q002.datum215.exponent Elkies28.K28Q002.datum216.exponent Elkies28.K28Q002.datum217.exponent
    Elkies28.K28Q002.datum215.root Elkies28.K28Q002.datum216.root Elkies28.K28Q002.datum217.root
    18432 18433 18434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum215 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum215 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum216 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum216 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum216 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum217 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum217 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum217 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136728) =
      [(18432, 2), (18433, 2), (18434, 2)])

/-- Fully split scalar CSR row 136729, above 205319. -/
theorem row_136729 : ordinaryPi (FullData.A.row (136729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205319) := ⟨Elkies28.K28Q002.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136729 : Fin 149155) 205319
    Elkies28.K28Q002.datum219.translatedRoot Elkies28.K28Q002.datum220.translatedRoot Elkies28.K28Q002.datum221.translatedRoot
    Elkies28.K28Q002.datum219.exponent Elkies28.K28Q002.datum220.exponent Elkies28.K28Q002.datum221.exponent
    Elkies28.K28Q002.datum219.root Elkies28.K28Q002.datum220.root Elkies28.K28Q002.datum221.root
    18436 18437 18438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum219 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum219 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum220 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum220 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum220 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum221 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum221 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum221 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136729) =
      [(18436, 2), (18437, 2), (18438, 2)])

/-- Fully split scalar CSR row 136730, above 205427. -/
theorem row_136730 : ordinaryPi (FullData.A.row (136730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205427) := ⟨Elkies28.K28Q002.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136730 : Fin 149155) 205427
    Elkies28.K28Q002.datum226.translatedRoot Elkies28.K28Q002.datum227.translatedRoot Elkies28.K28Q002.datum228.translatedRoot
    Elkies28.K28Q002.datum226.exponent Elkies28.K28Q002.datum227.exponent Elkies28.K28Q002.datum228.exponent
    Elkies28.K28Q002.datum226.root Elkies28.K28Q002.datum227.root Elkies28.K28Q002.datum228.root
    18443 18444 18445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum226 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum226 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum226 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum227 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum227 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum227 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum228 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum228 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum228 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136730) =
      [(18443, 2), (18444, 2), (18445, 2)])

/-- Fully split scalar CSR row 136731, above 205463. -/
theorem row_136731 : ordinaryPi (FullData.A.row (136731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205463) := ⟨Elkies28.K28Q002.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136731 : Fin 149155) 205463
    Elkies28.K28Q002.datum231.translatedRoot Elkies28.K28Q002.datum232.translatedRoot Elkies28.K28Q002.datum233.translatedRoot
    Elkies28.K28Q002.datum231.exponent Elkies28.K28Q002.datum232.exponent Elkies28.K28Q002.datum233.exponent
    Elkies28.K28Q002.datum231.root Elkies28.K28Q002.datum232.root Elkies28.K28Q002.datum233.root
    18448 18449 18450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum231 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum231 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum231 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum232 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum232 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum232 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum233 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum233 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum233 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136731) =
      [(18448, 2), (18449, 2), (18450, 2)])

/-- Fully split scalar CSR row 136732, above 205519. -/
theorem row_136732 : ordinaryPi (FullData.A.row (136732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205519) := ⟨Elkies28.K28Q002.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136732 : Fin 149155) 205519
    Elkies28.K28Q002.datum237.translatedRoot Elkies28.K28Q002.datum238.translatedRoot Elkies28.K28Q002.datum239.translatedRoot
    Elkies28.K28Q002.datum237.exponent Elkies28.K28Q002.datum238.exponent Elkies28.K28Q002.datum239.exponent
    Elkies28.K28Q002.datum237.root Elkies28.K28Q002.datum238.root Elkies28.K28Q002.datum239.root
    18454 18455 18456
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum237 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum237 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum238 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum238 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum238 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum239 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum239 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum239 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18456, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136732) =
      [(18454, 2), (18455, 2), (18456, 2)])

/-- Fully split scalar CSR row 136733, above 205537. -/
theorem row_136733 : ordinaryPi (FullData.A.row (136733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205537) := ⟨Elkies28.K28Q002.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136733 : Fin 149155) 205537
    Elkies28.K28Q002.datum240.translatedRoot Elkies28.K28Q002.datum241.translatedRoot Elkies28.K28Q002.datum242.translatedRoot
    Elkies28.K28Q002.datum240.exponent Elkies28.K28Q002.datum241.exponent Elkies28.K28Q002.datum242.exponent
    Elkies28.K28Q002.datum240.root Elkies28.K28Q002.datum241.root Elkies28.K28Q002.datum242.root
    18457 18458 18459
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum240 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum240 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum240 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum241 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum241 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum241 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum242 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum242 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum242 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18459, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136733) =
      [(18457, 2), (18458, 2), (18459, 2)])

/-- Fully split scalar CSR row 136734, above 205559. -/
theorem row_136734 : ordinaryPi (FullData.A.row (136734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205559) := ⟨Elkies28.K28Q002.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136734 : Fin 149155) 205559
    Elkies28.K28Q002.datum245.translatedRoot Elkies28.K28Q002.datum246.translatedRoot Elkies28.K28Q002.datum247.translatedRoot
    Elkies28.K28Q002.datum245.exponent Elkies28.K28Q002.datum246.exponent Elkies28.K28Q002.datum247.exponent
    Elkies28.K28Q002.datum245.root Elkies28.K28Q002.datum246.root Elkies28.K28Q002.datum247.root
    18462 18463 18464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum245 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum245 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum245 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum246 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum246 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum246 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum247 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum247 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum247 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136734) =
      [(18462, 2), (18463, 2), (18464, 2)])

/-- Fully split scalar CSR row 136735, above 205949. -/
theorem row_136735 : ordinaryPi (FullData.A.row (136735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205949) := ⟨Elkies28.K28Q002.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136735 : Fin 149155) 205949
    Elkies28.K28Q002.datum264.translatedRoot Elkies28.K28Q002.datum265.translatedRoot Elkies28.K28Q002.datum266.translatedRoot
    Elkies28.K28Q002.datum264.exponent Elkies28.K28Q002.datum265.exponent Elkies28.K28Q002.datum266.exponent
    Elkies28.K28Q002.datum264.root Elkies28.K28Q002.datum265.root Elkies28.K28Q002.datum266.root
    18481 18482 18483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum264 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum264 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum265 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum265 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum266 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum266 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136735) =
      [(18481, 2), (18482, 2), (18483, 2)])

/-- Fully split scalar CSR row 136736, above 205981. -/
theorem row_136736 : ordinaryPi (FullData.A.row (136736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 205981) := ⟨Elkies28.K28Q002.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136736 : Fin 149155) 205981
    Elkies28.K28Q002.datum268.translatedRoot Elkies28.K28Q002.datum269.translatedRoot Elkies28.K28Q002.datum270.translatedRoot
    Elkies28.K28Q002.datum268.exponent Elkies28.K28Q002.datum269.exponent Elkies28.K28Q002.datum270.exponent
    Elkies28.K28Q002.datum268.root Elkies28.K28Q002.datum269.root Elkies28.K28Q002.datum270.root
    18485 18486 18487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum268 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum268 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum268 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum269 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum269 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum269 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum270 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum270 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum270 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136736) =
      [(18485, 2), (18486, 2), (18487, 2)])

/-- Fully split scalar CSR row 136737, above 206081. -/
theorem row_136737 : ordinaryPi (FullData.A.row (136737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 206081) := ⟨Elkies28.K28Q002.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136737 : Fin 149155) 206081
    Elkies28.K28Q002.datum277.translatedRoot Elkies28.K28Q002.datum278.translatedRoot Elkies28.K28Q002.datum279.translatedRoot
    Elkies28.K28Q002.datum277.exponent Elkies28.K28Q002.datum278.exponent Elkies28.K28Q002.datum279.exponent
    Elkies28.K28Q002.datum277.root Elkies28.K28Q002.datum278.root Elkies28.K28Q002.datum279.root
    18494 18495 18496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum277 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum277 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum277 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum278 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum278 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum278 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum279 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum279 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum279 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136737) =
      [(18494, 2), (18495, 2), (18496, 2)])

/-- Fully split scalar CSR row 136738, above 206237. -/
theorem row_136738 : ordinaryPi (FullData.A.row (136738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 206237) := ⟨Elkies28.K28Q002.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136738 : Fin 149155) 206237
    Elkies28.K28Q002.datum284.translatedRoot Elkies28.K28Q002.datum285.translatedRoot Elkies28.K28Q002.datum286.translatedRoot
    Elkies28.K28Q002.datum284.exponent Elkies28.K28Q002.datum285.exponent Elkies28.K28Q002.datum286.exponent
    Elkies28.K28Q002.datum284.root Elkies28.K28Q002.datum285.root Elkies28.K28Q002.datum286.root
    18501 18502 18503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum284 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum284 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum284 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum285 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum285 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum285 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum286 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum286 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum286 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136738) =
      [(18501, 2), (18502, 2), (18503, 2)])

/-- Fully split scalar CSR row 136739, above 206281. -/
theorem row_136739 : ordinaryPi (FullData.A.row (136739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 206281) := ⟨Elkies28.K28Q002.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136739 : Fin 149155) 206281
    Elkies28.K28Q002.datum290.translatedRoot Elkies28.K28Q002.datum291.translatedRoot Elkies28.K28Q002.datum292.translatedRoot
    Elkies28.K28Q002.datum290.exponent Elkies28.K28Q002.datum291.exponent Elkies28.K28Q002.datum292.exponent
    Elkies28.K28Q002.datum290.root Elkies28.K28Q002.datum291.root Elkies28.K28Q002.datum292.root
    18507 18508 18509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum290 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum290 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum291 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum291 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum292 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum292 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum292 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136739) =
      [(18507, 2), (18508, 2), (18509, 2)])

/-- Fully split scalar CSR row 136740, above 206351. -/
theorem row_136740 : ordinaryPi (FullData.A.row (136740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 206351) := ⟨Elkies28.K28Q002.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136740 : Fin 149155) 206351
    Elkies28.K28Q002.datum297.translatedRoot Elkies28.K28Q002.datum298.translatedRoot Elkies28.K28Q002.datum299.translatedRoot
    Elkies28.K28Q002.datum297.exponent Elkies28.K28Q002.datum298.exponent Elkies28.K28Q002.datum299.exponent
    Elkies28.K28Q002.datum297.root Elkies28.K28Q002.datum298.root Elkies28.K28Q002.datum299.root
    18514 18515 18516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum297 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum297 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum297 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum298 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum298 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum299 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum299 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136740) =
      [(18514, 2), (18515, 2), (18516, 2)])

/-- Fully split scalar CSR row 136741, above 206477. -/
theorem row_136741 : ordinaryPi (FullData.A.row (136741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 206477) := ⟨Elkies28.K28Q002.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136741 : Fin 149155) 206477
    Elkies28.K28Q002.datum305.translatedRoot Elkies28.K28Q002.datum306.translatedRoot Elkies28.K28Q002.datum307.translatedRoot
    Elkies28.K28Q002.datum305.exponent Elkies28.K28Q002.datum306.exponent Elkies28.K28Q002.datum307.exponent
    Elkies28.K28Q002.datum305.root Elkies28.K28Q002.datum306.root Elkies28.K28Q002.datum307.root
    18522 18523 18524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum305 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum305 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum306 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum306 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum307 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum307 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136741) =
      [(18522, 2), (18523, 2), (18524, 2)])

/-- Fully split scalar CSR row 136742, above 206519. -/
theorem row_136742 : ordinaryPi (FullData.A.row (136742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 206519) := ⟨Elkies28.K28Q002.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136742 : Fin 149155) 206519
    Elkies28.K28Q002.datum309.translatedRoot Elkies28.K28Q002.datum310.translatedRoot Elkies28.K28Q002.datum311.translatedRoot
    Elkies28.K28Q002.datum309.exponent Elkies28.K28Q002.datum310.exponent Elkies28.K28Q002.datum311.exponent
    Elkies28.K28Q002.datum309.root Elkies28.K28Q002.datum310.root Elkies28.K28Q002.datum311.root
    18526 18527 18528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum309 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum309 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum309 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum310 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum310 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum310 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum311 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum311 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum311 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136742) =
      [(18526, 2), (18527, 2), (18528, 2)])

/-- Fully split scalar CSR row 136743, above 206597. -/
theorem row_136743 : ordinaryPi (FullData.A.row (136743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 206597) := ⟨Elkies28.K28Q002.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136743 : Fin 149155) 206597
    Elkies28.K28Q002.datum314.translatedRoot Elkies28.K28Q002.datum315.translatedRoot Elkies28.K28Q002.datum316.translatedRoot
    Elkies28.K28Q002.datum314.exponent Elkies28.K28Q002.datum315.exponent Elkies28.K28Q002.datum316.exponent
    Elkies28.K28Q002.datum314.root Elkies28.K28Q002.datum315.root Elkies28.K28Q002.datum316.root
    18531 18532 18533
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum314 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum314 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum314 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum315 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum315 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum315 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum316 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum316 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum316 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18533, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136743) =
      [(18531, 2), (18532, 2), (18533, 2)])

/-- Fully split scalar CSR row 136744, above 206651. -/
theorem row_136744 : ordinaryPi (FullData.A.row (136744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 206651) := ⟨Elkies28.K28Q002.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136744 : Fin 149155) 206651
    Elkies28.K28Q002.datum321.translatedRoot Elkies28.K28Q002.datum322.translatedRoot Elkies28.K28Q002.datum323.translatedRoot
    Elkies28.K28Q002.datum321.exponent Elkies28.K28Q002.datum322.exponent Elkies28.K28Q002.datum323.exponent
    Elkies28.K28Q002.datum321.root Elkies28.K28Q002.datum322.root Elkies28.K28Q002.datum323.root
    18538 18539 18540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum321 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum321 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum321 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum322 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum322 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum322 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum323 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum323 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum323 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136744) =
      [(18538, 2), (18539, 2), (18540, 2)])

/-- Fully split scalar CSR row 136745, above 206917. -/
theorem row_136745 : ordinaryPi (FullData.A.row (136745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 206917) := ⟨Elkies28.K28Q002.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136745 : Fin 149155) 206917
    Elkies28.K28Q002.datum334.translatedRoot Elkies28.K28Q002.datum335.translatedRoot Elkies28.K28Q002.datum336.translatedRoot
    Elkies28.K28Q002.datum334.exponent Elkies28.K28Q002.datum335.exponent Elkies28.K28Q002.datum336.exponent
    Elkies28.K28Q002.datum334.root Elkies28.K28Q002.datum335.root Elkies28.K28Q002.datum336.root
    18551 18552 18553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum334 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum334 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum334 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum335 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum335 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum335 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum336 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum336 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum336 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136745) =
      [(18551, 2), (18552, 2), (18553, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
