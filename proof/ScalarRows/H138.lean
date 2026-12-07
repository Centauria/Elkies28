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
/-- Fully split scalar CSR row 147446, above 1056241. -/
theorem row_147446 : ordinaryPi (FullData.A.row (147446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056241) := ⟨Elkies28.K28Z035.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147446 : Fin 149155) 1056241
    Elkies28.K28Z035.datum109.translatedRoot Elkies28.K28Z035.datum110.translatedRoot Elkies28.K28Z035.datum111.translatedRoot
    Elkies28.K28Z035.datum109.exponent Elkies28.K28Z035.datum110.exponent Elkies28.K28Z035.datum111.exponent
    Elkies28.K28Z035.datum109.root Elkies28.K28Z035.datum110.root Elkies28.K28Z035.datum111.root
    82526 82527 82528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum109 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum109 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum109 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum110 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum110 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum110 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum111 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum111 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum111 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147446) =
      [(82526, 2), (82527, 2), (82528, 2)])

/-- Fully split scalar CSR row 147447, above 1056269. -/
theorem row_147447 : ordinaryPi (FullData.A.row (147447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056269) := ⟨Elkies28.K28Z035.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147447 : Fin 149155) 1056269
    Elkies28.K28Z035.datum113.translatedRoot Elkies28.K28Z035.datum114.translatedRoot Elkies28.K28Z035.datum115.translatedRoot
    Elkies28.K28Z035.datum113.exponent Elkies28.K28Z035.datum114.exponent Elkies28.K28Z035.datum115.exponent
    Elkies28.K28Z035.datum113.root Elkies28.K28Z035.datum114.root Elkies28.K28Z035.datum115.root
    82530 82531 82532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum113 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum113 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum113 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum114 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum114 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum114 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum115 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum115 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum115 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147447) =
      [(82530, 2), (82531, 2), (82532, 2)])

/-- Fully split scalar CSR row 147448, above 1056281. -/
theorem row_147448 : ordinaryPi (FullData.A.row (147448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056281) := ⟨Elkies28.K28Z035.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147448 : Fin 149155) 1056281
    Elkies28.K28Z035.datum116.translatedRoot Elkies28.K28Z035.datum117.translatedRoot Elkies28.K28Z035.datum118.translatedRoot
    Elkies28.K28Z035.datum116.exponent Elkies28.K28Z035.datum117.exponent Elkies28.K28Z035.datum118.exponent
    Elkies28.K28Z035.datum116.root Elkies28.K28Z035.datum117.root Elkies28.K28Z035.datum118.root
    82533 82534 82535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum116 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum116 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum116 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum117 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum117 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum117 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum118 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum118 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum118 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147448) =
      [(82533, 2), (82534, 2), (82535, 2)])

/-- Fully split scalar CSR row 147449, above 1056443. -/
theorem row_147449 : ordinaryPi (FullData.A.row (147449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056443) := ⟨Elkies28.K28Z035.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147449 : Fin 149155) 1056443
    Elkies28.K28Z035.datum126.translatedRoot Elkies28.K28Z035.datum127.translatedRoot Elkies28.K28Z035.datum128.translatedRoot
    Elkies28.K28Z035.datum126.exponent Elkies28.K28Z035.datum127.exponent Elkies28.K28Z035.datum128.exponent
    Elkies28.K28Z035.datum126.root Elkies28.K28Z035.datum127.root Elkies28.K28Z035.datum128.root
    82543 82544 82545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum126 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum126 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum126 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum127 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum127 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum127 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum128 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum128 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum128 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147449) =
      [(82543, 2), (82544, 2), (82545, 2)])

/-- Fully split scalar CSR row 147450, above 1056569. -/
theorem row_147450 : ordinaryPi (FullData.A.row (147450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056569) := ⟨Elkies28.K28Z035.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147450 : Fin 149155) 1056569
    Elkies28.K28Z035.datum136.translatedRoot Elkies28.K28Z035.datum137.translatedRoot Elkies28.K28Z035.datum138.translatedRoot
    Elkies28.K28Z035.datum136.exponent Elkies28.K28Z035.datum137.exponent Elkies28.K28Z035.datum138.exponent
    Elkies28.K28Z035.datum136.root Elkies28.K28Z035.datum137.root Elkies28.K28Z035.datum138.root
    82553 82554 82555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum136 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum136 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum136 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum137 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum137 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum137 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum138 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum138 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum138 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147450) =
      [(82553, 2), (82554, 2), (82555, 2)])

/-- Fully split scalar CSR row 147451, above 1056577. -/
theorem row_147451 : ordinaryPi (FullData.A.row (147451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056577) := ⟨Elkies28.K28Z035.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147451 : Fin 149155) 1056577
    Elkies28.K28Z035.datum139.translatedRoot Elkies28.K28Z035.datum140.translatedRoot Elkies28.K28Z035.datum141.translatedRoot
    Elkies28.K28Z035.datum139.exponent Elkies28.K28Z035.datum140.exponent Elkies28.K28Z035.datum141.exponent
    Elkies28.K28Z035.datum139.root Elkies28.K28Z035.datum140.root Elkies28.K28Z035.datum141.root
    82556 82557 82558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum139 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum139 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum139 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum140 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum140 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum140 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum141 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum141 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum141 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147451) =
      [(82556, 2), (82557, 2), (82558, 2)])

/-- Fully split scalar CSR row 147452, above 1056613. -/
theorem row_147452 : ordinaryPi (FullData.A.row (147452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056613) := ⟨Elkies28.K28Z035.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147452 : Fin 149155) 1056613
    Elkies28.K28Z035.datum142.translatedRoot Elkies28.K28Z035.datum143.translatedRoot Elkies28.K28Z035.datum144.translatedRoot
    Elkies28.K28Z035.datum142.exponent Elkies28.K28Z035.datum143.exponent Elkies28.K28Z035.datum144.exponent
    Elkies28.K28Z035.datum142.root Elkies28.K28Z035.datum143.root Elkies28.K28Z035.datum144.root
    82559 82560 82561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum142 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum142 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum142 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum143 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum143 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum143 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum144 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum144 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum144 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147452) =
      [(82559, 2), (82560, 2), (82561, 2)])

/-- Fully split scalar CSR row 147453, above 1056617. -/
theorem row_147453 : ordinaryPi (FullData.A.row (147453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056617) := ⟨Elkies28.K28Z035.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147453 : Fin 149155) 1056617
    Elkies28.K28Z035.datum145.translatedRoot Elkies28.K28Z035.datum146.translatedRoot Elkies28.K28Z035.datum147.translatedRoot
    Elkies28.K28Z035.datum145.exponent Elkies28.K28Z035.datum146.exponent Elkies28.K28Z035.datum147.exponent
    Elkies28.K28Z035.datum145.root Elkies28.K28Z035.datum146.root Elkies28.K28Z035.datum147.root
    82562 82563 82564
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum145 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum145 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum145 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum146 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum146 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum146 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum147 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum147 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum147 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82564, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147453) =
      [(82562, 2), (82563, 2), (82564, 2)])

/-- Fully split scalar CSR row 147454, above 1056623. -/
theorem row_147454 : ordinaryPi (FullData.A.row (147454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056623) := ⟨Elkies28.K28Z035.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147454 : Fin 149155) 1056623
    Elkies28.K28Z035.datum148.translatedRoot Elkies28.K28Z035.datum149.translatedRoot Elkies28.K28Z035.datum150.translatedRoot
    Elkies28.K28Z035.datum148.exponent Elkies28.K28Z035.datum149.exponent Elkies28.K28Z035.datum150.exponent
    Elkies28.K28Z035.datum148.root Elkies28.K28Z035.datum149.root Elkies28.K28Z035.datum150.root
    82565 82566 82567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum148 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum148 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum148 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum149 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum149 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum149 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum150 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum150 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum150 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147454) =
      [(82565, 2), (82566, 2), (82567, 2)])

/-- Fully split scalar CSR row 147455, above 1056659. -/
theorem row_147455 : ordinaryPi (FullData.A.row (147455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056659) := ⟨Elkies28.K28Z035.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147455 : Fin 149155) 1056659
    Elkies28.K28Z035.datum151.translatedRoot Elkies28.K28Z035.datum152.translatedRoot Elkies28.K28Z035.datum153.translatedRoot
    Elkies28.K28Z035.datum151.exponent Elkies28.K28Z035.datum152.exponent Elkies28.K28Z035.datum153.exponent
    Elkies28.K28Z035.datum151.root Elkies28.K28Z035.datum152.root Elkies28.K28Z035.datum153.root
    82568 82569 82570
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum151 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum151 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum151 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum152 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum152 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum152 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum153 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum153 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum153 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82570, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147455) =
      [(82568, 2), (82569, 2), (82570, 2)])

/-- Fully split scalar CSR row 147456, above 1056667. -/
theorem row_147456 : ordinaryPi (FullData.A.row (147456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056667) := ⟨Elkies28.K28Z035.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147456 : Fin 149155) 1056667
    Elkies28.K28Z035.datum154.translatedRoot Elkies28.K28Z035.datum155.translatedRoot Elkies28.K28Z035.datum156.translatedRoot
    Elkies28.K28Z035.datum154.exponent Elkies28.K28Z035.datum155.exponent Elkies28.K28Z035.datum156.exponent
    Elkies28.K28Z035.datum154.root Elkies28.K28Z035.datum155.root Elkies28.K28Z035.datum156.root
    82571 82572 82573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum154 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum154 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum154 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum155 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum155 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum155 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum156 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum156 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum156 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147456) =
      [(82571, 2), (82572, 2), (82573, 2)])

/-- Fully split scalar CSR row 147457, above 1056707. -/
theorem row_147457 : ordinaryPi (FullData.A.row (147457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056707) := ⟨Elkies28.K28Z035.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147457 : Fin 149155) 1056707
    Elkies28.K28Z035.datum157.translatedRoot Elkies28.K28Z035.datum158.translatedRoot Elkies28.K28Z035.datum159.translatedRoot
    Elkies28.K28Z035.datum157.exponent Elkies28.K28Z035.datum158.exponent Elkies28.K28Z035.datum159.exponent
    Elkies28.K28Z035.datum157.root Elkies28.K28Z035.datum158.root Elkies28.K28Z035.datum159.root
    82574 82575 82576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum157 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum157 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum157 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum158 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum158 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum158 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum159 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum159 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum159 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147457) =
      [(82574, 2), (82575, 2), (82576, 2)])

/-- Fully split scalar CSR row 147458, above 1056719. -/
theorem row_147458 : ordinaryPi (FullData.A.row (147458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056719) := ⟨Elkies28.K28Z035.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147458 : Fin 149155) 1056719
    Elkies28.K28Z035.datum160.translatedRoot Elkies28.K28Z035.datum161.translatedRoot Elkies28.K28Z035.datum162.translatedRoot
    Elkies28.K28Z035.datum160.exponent Elkies28.K28Z035.datum161.exponent Elkies28.K28Z035.datum162.exponent
    Elkies28.K28Z035.datum160.root Elkies28.K28Z035.datum161.root Elkies28.K28Z035.datum162.root
    82577 82578 82579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum160 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum160 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum160 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum161 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum161 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum161 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum162 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum162 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum162 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147458) =
      [(82577, 2), (82578, 2), (82579, 2)])

/-- Fully split scalar CSR row 147459, above 1056949. -/
theorem row_147459 : ordinaryPi (FullData.A.row (147459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056949) := ⟨Elkies28.K28Z035.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147459 : Fin 149155) 1056949
    Elkies28.K28Z035.datum168.translatedRoot Elkies28.K28Z035.datum169.translatedRoot Elkies28.K28Z035.datum170.translatedRoot
    Elkies28.K28Z035.datum168.exponent Elkies28.K28Z035.datum169.exponent Elkies28.K28Z035.datum170.exponent
    Elkies28.K28Z035.datum168.root Elkies28.K28Z035.datum169.root Elkies28.K28Z035.datum170.root
    82585 82586 82587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum168 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum168 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum168 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum169 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum169 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum169 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum170 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum170 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum170 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147459) =
      [(82585, 2), (82586, 2), (82587, 2)])

/-- Fully split scalar CSR row 147460, above 1057391. -/
theorem row_147460 : ordinaryPi (FullData.A.row (147460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1057391) := ⟨Elkies28.K28Z035.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147460 : Fin 149155) 1057391
    Elkies28.K28Z035.datum188.translatedRoot Elkies28.K28Z035.datum189.translatedRoot Elkies28.K28Z035.datum190.translatedRoot
    Elkies28.K28Z035.datum188.exponent Elkies28.K28Z035.datum189.exponent Elkies28.K28Z035.datum190.exponent
    Elkies28.K28Z035.datum188.root Elkies28.K28Z035.datum189.root Elkies28.K28Z035.datum190.root
    82605 82606 82607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum188 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum188 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum188 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum189 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum189 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum189 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum190 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum190 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum190 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147460) =
      [(82605, 2), (82606, 2), (82607, 2)])

/-- Fully split scalar CSR row 147461, above 1057393. -/
theorem row_147461 : ordinaryPi (FullData.A.row (147461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1057393) := ⟨Elkies28.K28Z035.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147461 : Fin 149155) 1057393
    Elkies28.K28Z035.datum191.translatedRoot Elkies28.K28Z035.datum192.translatedRoot Elkies28.K28Z035.datum193.translatedRoot
    Elkies28.K28Z035.datum191.exponent Elkies28.K28Z035.datum192.exponent Elkies28.K28Z035.datum193.exponent
    Elkies28.K28Z035.datum191.root Elkies28.K28Z035.datum192.root Elkies28.K28Z035.datum193.root
    82608 82609 82610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum191 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum191 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum191 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum192 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum192 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum192 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum193 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum193 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum193 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147461) =
      [(82608, 2), (82609, 2), (82610, 2)])

/-- Fully split scalar CSR row 147462, above 1057541. -/
theorem row_147462 : ordinaryPi (FullData.A.row (147462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1057541) := ⟨Elkies28.K28Z035.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147462 : Fin 149155) 1057541
    Elkies28.K28Z035.datum197.translatedRoot Elkies28.K28Z035.datum198.translatedRoot Elkies28.K28Z035.datum199.translatedRoot
    Elkies28.K28Z035.datum197.exponent Elkies28.K28Z035.datum198.exponent Elkies28.K28Z035.datum199.exponent
    Elkies28.K28Z035.datum197.root Elkies28.K28Z035.datum198.root Elkies28.K28Z035.datum199.root
    82614 82615 82616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum197 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum197 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum197 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum198 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum198 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum198 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum199 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum199 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum199 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147462) =
      [(82614, 2), (82615, 2), (82616, 2)])

/-- Fully split scalar CSR row 147463, above 1057607. -/
theorem row_147463 : ordinaryPi (FullData.A.row (147463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1057607) := ⟨Elkies28.K28Z035.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147463 : Fin 149155) 1057607
    Elkies28.K28Z035.datum203.translatedRoot Elkies28.K28Z035.datum204.translatedRoot Elkies28.K28Z035.datum205.translatedRoot
    Elkies28.K28Z035.datum203.exponent Elkies28.K28Z035.datum204.exponent Elkies28.K28Z035.datum205.exponent
    Elkies28.K28Z035.datum203.root Elkies28.K28Z035.datum204.root Elkies28.K28Z035.datum205.root
    82620 82621 82622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum203 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum203 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum203 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum204 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum204 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum204 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum205 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum205 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum205 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147463) =
      [(82620, 2), (82621, 2), (82622, 2)])

/-- Fully split scalar CSR row 147464, above 1057643. -/
theorem row_147464 : ordinaryPi (FullData.A.row (147464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1057643) := ⟨Elkies28.K28Z035.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147464 : Fin 149155) 1057643
    Elkies28.K28Z035.datum207.translatedRoot Elkies28.K28Z035.datum208.translatedRoot Elkies28.K28Z035.datum209.translatedRoot
    Elkies28.K28Z035.datum207.exponent Elkies28.K28Z035.datum208.exponent Elkies28.K28Z035.datum209.exponent
    Elkies28.K28Z035.datum207.root Elkies28.K28Z035.datum208.root Elkies28.K28Z035.datum209.root
    82624 82625 82626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum207 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum207 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum207 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum208 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum208 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum208 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum209 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum209 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum209 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147464) =
      [(82624, 2), (82625, 2), (82626, 2)])

/-- Fully split scalar CSR row 147465, above 1057657. -/
theorem row_147465 : ordinaryPi (FullData.A.row (147465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1057657) := ⟨Elkies28.K28Z035.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147465 : Fin 149155) 1057657
    Elkies28.K28Z035.datum210.translatedRoot Elkies28.K28Z035.datum211.translatedRoot Elkies28.K28Z035.datum212.translatedRoot
    Elkies28.K28Z035.datum210.exponent Elkies28.K28Z035.datum211.exponent Elkies28.K28Z035.datum212.exponent
    Elkies28.K28Z035.datum210.root Elkies28.K28Z035.datum211.root Elkies28.K28Z035.datum212.root
    82627 82628 82629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum210 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum210 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum210 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum211 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum211 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum211 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum212 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum212 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum212 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147465) =
      [(82627, 2), (82628, 2), (82629, 2)])

/-- Fully split scalar CSR row 147466, above 1057663. -/
theorem row_147466 : ordinaryPi (FullData.A.row (147466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1057663) := ⟨Elkies28.K28Z035.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147466 : Fin 149155) 1057663
    Elkies28.K28Z035.datum213.translatedRoot Elkies28.K28Z035.datum214.translatedRoot Elkies28.K28Z035.datum215.translatedRoot
    Elkies28.K28Z035.datum213.exponent Elkies28.K28Z035.datum214.exponent Elkies28.K28Z035.datum215.exponent
    Elkies28.K28Z035.datum213.root Elkies28.K28Z035.datum214.root Elkies28.K28Z035.datum215.root
    82630 82631 82632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum213 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum213 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum213 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum214 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum214 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum214 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum215 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum215 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum215 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147466) =
      [(82630, 2), (82631, 2), (82632, 2)])

/-- Fully split scalar CSR row 147467, above 1057681. -/
theorem row_147467 : ordinaryPi (FullData.A.row (147467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1057681) := ⟨Elkies28.K28Z035.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147467 : Fin 149155) 1057681
    Elkies28.K28Z035.datum216.translatedRoot Elkies28.K28Z035.datum217.translatedRoot Elkies28.K28Z035.datum218.translatedRoot
    Elkies28.K28Z035.datum216.exponent Elkies28.K28Z035.datum217.exponent Elkies28.K28Z035.datum218.exponent
    Elkies28.K28Z035.datum216.root Elkies28.K28Z035.datum217.root Elkies28.K28Z035.datum218.root
    82633 82634 82635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum216 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum216 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum216 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum217 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum217 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum217 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum218 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum218 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum218 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147467) =
      [(82633, 2), (82634, 2), (82635, 2)])

/-- Fully split scalar CSR row 147468, above 1057739. -/
theorem row_147468 : ordinaryPi (FullData.A.row (147468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1057739) := ⟨Elkies28.K28Z035.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147468 : Fin 149155) 1057739
    Elkies28.K28Z035.datum221.translatedRoot Elkies28.K28Z035.datum222.translatedRoot Elkies28.K28Z035.datum223.translatedRoot
    Elkies28.K28Z035.datum221.exponent Elkies28.K28Z035.datum222.exponent Elkies28.K28Z035.datum223.exponent
    Elkies28.K28Z035.datum221.root Elkies28.K28Z035.datum222.root Elkies28.K28Z035.datum223.root
    82638 82639 82640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum221 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum221 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum221 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum222 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum222 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum222 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum223 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum223 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum223 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147468) =
      [(82638, 2), (82639, 2), (82640, 2)])

/-- Fully split scalar CSR row 147469, above 1057897. -/
theorem row_147469 : ordinaryPi (FullData.A.row (147469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1057897) := ⟨Elkies28.K28Z035.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147469 : Fin 149155) 1057897
    Elkies28.K28Z035.datum229.translatedRoot Elkies28.K28Z035.datum230.translatedRoot Elkies28.K28Z035.datum231.translatedRoot
    Elkies28.K28Z035.datum229.exponent Elkies28.K28Z035.datum230.exponent Elkies28.K28Z035.datum231.exponent
    Elkies28.K28Z035.datum229.root Elkies28.K28Z035.datum230.root Elkies28.K28Z035.datum231.root
    82646 82647 82648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum229 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum229 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum229 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum230 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum230 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum230 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum231 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum231 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum231 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147469) =
      [(82646, 2), (82647, 2), (82648, 2)])

/-- Fully split scalar CSR row 147470, above 1057907. -/
theorem row_147470 : ordinaryPi (FullData.A.row (147470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1057907) := ⟨Elkies28.K28Z035.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147470 : Fin 149155) 1057907
    Elkies28.K28Z035.datum232.translatedRoot Elkies28.K28Z035.datum233.translatedRoot Elkies28.K28Z035.datum234.translatedRoot
    Elkies28.K28Z035.datum232.exponent Elkies28.K28Z035.datum233.exponent Elkies28.K28Z035.datum234.exponent
    Elkies28.K28Z035.datum232.root Elkies28.K28Z035.datum233.root Elkies28.K28Z035.datum234.root
    82649 82650 82651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum232 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum232 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum232 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum233 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum233 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum233 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum234 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum234 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum234 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147470) =
      [(82649, 2), (82650, 2), (82651, 2)])

/-- Fully split scalar CSR row 147471, above 1057981. -/
theorem row_147471 : ordinaryPi (FullData.A.row (147471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1057981) := ⟨Elkies28.K28Z035.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147471 : Fin 149155) 1057981
    Elkies28.K28Z035.datum237.translatedRoot Elkies28.K28Z035.datum238.translatedRoot Elkies28.K28Z035.datum239.translatedRoot
    Elkies28.K28Z035.datum237.exponent Elkies28.K28Z035.datum238.exponent Elkies28.K28Z035.datum239.exponent
    Elkies28.K28Z035.datum237.root Elkies28.K28Z035.datum238.root Elkies28.K28Z035.datum239.root
    82654 82655 82656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum237 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum237 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum237 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum238 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum238 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum238 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum239 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum239 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum239 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147471) =
      [(82654, 2), (82655, 2), (82656, 2)])

/-- Fully split scalar CSR row 147472, above 1058077. -/
theorem row_147472 : ordinaryPi (FullData.A.row (147472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058077) := ⟨Elkies28.K28Z035.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147472 : Fin 149155) 1058077
    Elkies28.K28Z035.datum244.translatedRoot Elkies28.K28Z035.datum245.translatedRoot Elkies28.K28Z035.datum246.translatedRoot
    Elkies28.K28Z035.datum244.exponent Elkies28.K28Z035.datum245.exponent Elkies28.K28Z035.datum246.exponent
    Elkies28.K28Z035.datum244.root Elkies28.K28Z035.datum245.root Elkies28.K28Z035.datum246.root
    82661 82662 82663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum244 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum244 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum244 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum245 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum245 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum245 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum246 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum246 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum246 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147472) =
      [(82661, 2), (82662, 2), (82663, 2)])

/-- Fully split scalar CSR row 147473, above 1058117. -/
theorem row_147473 : ordinaryPi (FullData.A.row (147473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058117) := ⟨Elkies28.K28Z035.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147473 : Fin 149155) 1058117
    Elkies28.K28Z035.datum248.translatedRoot Elkies28.K28Z035.datum249.translatedRoot Elkies28.K28Z035.datum250.translatedRoot
    Elkies28.K28Z035.datum248.exponent Elkies28.K28Z035.datum249.exponent Elkies28.K28Z035.datum250.exponent
    Elkies28.K28Z035.datum248.root Elkies28.K28Z035.datum249.root Elkies28.K28Z035.datum250.root
    82665 82666 82667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum248 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum248 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum248 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum249 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum249 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum249 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum250 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum250 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum250 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147473) =
      [(82665, 2), (82666, 2), (82667, 2)])

/-- Fully split scalar CSR row 147474, above 1058147. -/
theorem row_147474 : ordinaryPi (FullData.A.row (147474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058147) := ⟨Elkies28.K28Z035.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147474 : Fin 149155) 1058147
    Elkies28.K28Z035.datum251.translatedRoot Elkies28.K28Z035.datum252.translatedRoot Elkies28.K28Z035.datum253.translatedRoot
    Elkies28.K28Z035.datum251.exponent Elkies28.K28Z035.datum252.exponent Elkies28.K28Z035.datum253.exponent
    Elkies28.K28Z035.datum251.root Elkies28.K28Z035.datum252.root Elkies28.K28Z035.datum253.root
    82668 82669 82670
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum251 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum251 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum251 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum252 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum252 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum252 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum253 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum253 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum253 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82670, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147474) =
      [(82668, 2), (82669, 2), (82670, 2)])

/-- Fully split scalar CSR row 147475, above 1058149. -/
theorem row_147475 : ordinaryPi (FullData.A.row (147475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058149) := ⟨Elkies28.K28Z035.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147475 : Fin 149155) 1058149
    Elkies28.K28Z035.datum254.translatedRoot Elkies28.K28Z035.datum255.translatedRoot Elkies28.K28Z035.datum256.translatedRoot
    Elkies28.K28Z035.datum254.exponent Elkies28.K28Z035.datum255.exponent Elkies28.K28Z035.datum256.exponent
    Elkies28.K28Z035.datum254.root Elkies28.K28Z035.datum255.root Elkies28.K28Z035.datum256.root
    82671 82672 82673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum254 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum254 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum254 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum255 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum255 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum255 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum256 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum256 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum256 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147475) =
      [(82671, 2), (82672, 2), (82673, 2)])

/-- Fully split scalar CSR row 147476, above 1058171. -/
theorem row_147476 : ordinaryPi (FullData.A.row (147476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058171) := ⟨Elkies28.K28Z035.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147476 : Fin 149155) 1058171
    Elkies28.K28Z035.datum258.translatedRoot Elkies28.K28Z035.datum259.translatedRoot Elkies28.K28Z035.datum260.translatedRoot
    Elkies28.K28Z035.datum258.exponent Elkies28.K28Z035.datum259.exponent Elkies28.K28Z035.datum260.exponent
    Elkies28.K28Z035.datum258.root Elkies28.K28Z035.datum259.root Elkies28.K28Z035.datum260.root
    82675 82676 82677
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum258 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum258 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum258 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum259 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum259 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum259 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum260 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum260 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum260 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82677, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147476) =
      [(82675, 2), (82676, 2), (82677, 2)])

/-- Fully split scalar CSR row 147477, above 1058263. -/
theorem row_147477 : ordinaryPi (FullData.A.row (147477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058263) := ⟨Elkies28.K28Z035.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147477 : Fin 149155) 1058263
    Elkies28.K28Z035.datum266.translatedRoot Elkies28.K28Z035.datum267.translatedRoot Elkies28.K28Z035.datum268.translatedRoot
    Elkies28.K28Z035.datum266.exponent Elkies28.K28Z035.datum267.exponent Elkies28.K28Z035.datum268.exponent
    Elkies28.K28Z035.datum266.root Elkies28.K28Z035.datum267.root Elkies28.K28Z035.datum268.root
    82683 82684 82685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum266 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum266 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum266 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum267 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum267 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum267 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum268 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum268 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum268 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147477) =
      [(82683, 2), (82684, 2), (82685, 2)])

/-- Fully split scalar CSR row 147478, above 1058341. -/
theorem row_147478 : ordinaryPi (FullData.A.row (147478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058341) := ⟨Elkies28.K28Z035.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147478 : Fin 149155) 1058341
    Elkies28.K28Z035.datum272.translatedRoot Elkies28.K28Z035.datum273.translatedRoot Elkies28.K28Z035.datum274.translatedRoot
    Elkies28.K28Z035.datum272.exponent Elkies28.K28Z035.datum273.exponent Elkies28.K28Z035.datum274.exponent
    Elkies28.K28Z035.datum272.root Elkies28.K28Z035.datum273.root Elkies28.K28Z035.datum274.root
    82689 82690 82691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum272 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum272 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum272 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum273 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum273 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum273 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum274 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum274 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum274 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147478) =
      [(82689, 2), (82690, 2), (82691, 2)])

/-- Fully split scalar CSR row 147479, above 1058383. -/
theorem row_147479 : ordinaryPi (FullData.A.row (147479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058383) := ⟨Elkies28.K28Z035.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147479 : Fin 149155) 1058383
    Elkies28.K28Z035.datum278.translatedRoot Elkies28.K28Z035.datum279.translatedRoot Elkies28.K28Z035.datum280.translatedRoot
    Elkies28.K28Z035.datum278.exponent Elkies28.K28Z035.datum279.exponent Elkies28.K28Z035.datum280.exponent
    Elkies28.K28Z035.datum278.root Elkies28.K28Z035.datum279.root Elkies28.K28Z035.datum280.root
    82695 82696 82697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum278 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum278 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum278 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum279 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum279 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum279 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum280 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum280 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum280 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147479) =
      [(82695, 2), (82696, 2), (82697, 2)])

/-- Fully split scalar CSR row 147480, above 1058443. -/
theorem row_147480 : ordinaryPi (FullData.A.row (147480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058443) := ⟨Elkies28.K28Z035.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147480 : Fin 149155) 1058443
    Elkies28.K28Z035.datum284.translatedRoot Elkies28.K28Z035.datum285.translatedRoot Elkies28.K28Z035.datum286.translatedRoot
    Elkies28.K28Z035.datum284.exponent Elkies28.K28Z035.datum285.exponent Elkies28.K28Z035.datum286.exponent
    Elkies28.K28Z035.datum284.root Elkies28.K28Z035.datum285.root Elkies28.K28Z035.datum286.root
    82701 82702 82703
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum284 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum284 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum284 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum285 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum285 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum285 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum286 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum286 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum286 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82703, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147480) =
      [(82701, 2), (82702, 2), (82703, 2)])

/-- Fully split scalar CSR row 147481, above 1058479. -/
theorem row_147481 : ordinaryPi (FullData.A.row (147481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058479) := ⟨Elkies28.K28Z035.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147481 : Fin 149155) 1058479
    Elkies28.K28Z035.datum287.translatedRoot Elkies28.K28Z035.datum288.translatedRoot Elkies28.K28Z035.datum289.translatedRoot
    Elkies28.K28Z035.datum287.exponent Elkies28.K28Z035.datum288.exponent Elkies28.K28Z035.datum289.exponent
    Elkies28.K28Z035.datum287.root Elkies28.K28Z035.datum288.root Elkies28.K28Z035.datum289.root
    82704 82705 82706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum287 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum287 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum287 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum288 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum288 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum288 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum289 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum289 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum289 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147481) =
      [(82704, 2), (82705, 2), (82706, 2)])

/-- Fully split scalar CSR row 147482, above 1058597. -/
theorem row_147482 : ordinaryPi (FullData.A.row (147482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058597) := ⟨Elkies28.K28Z035.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147482 : Fin 149155) 1058597
    Elkies28.K28Z035.datum294.translatedRoot Elkies28.K28Z035.datum295.translatedRoot Elkies28.K28Z035.datum296.translatedRoot
    Elkies28.K28Z035.datum294.exponent Elkies28.K28Z035.datum295.exponent Elkies28.K28Z035.datum296.exponent
    Elkies28.K28Z035.datum294.root Elkies28.K28Z035.datum295.root Elkies28.K28Z035.datum296.root
    82711 82712 82713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum294 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum294 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum294 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum295 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum295 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum295 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum296 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum296 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum296 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147482) =
      [(82711, 2), (82712, 2), (82713, 2)])

/-- Fully split scalar CSR row 147483, above 1058639. -/
theorem row_147483 : ordinaryPi (FullData.A.row (147483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058639) := ⟨Elkies28.K28Z035.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147483 : Fin 149155) 1058639
    Elkies28.K28Z035.datum298.translatedRoot Elkies28.K28Z035.datum299.translatedRoot Elkies28.K28Z035.datum300.translatedRoot
    Elkies28.K28Z035.datum298.exponent Elkies28.K28Z035.datum299.exponent Elkies28.K28Z035.datum300.exponent
    Elkies28.K28Z035.datum298.root Elkies28.K28Z035.datum299.root Elkies28.K28Z035.datum300.root
    82715 82716 82717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum298 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum298 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum298 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum299 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum299 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum299 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum300 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum300 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum300 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147483) =
      [(82715, 2), (82716, 2), (82717, 2)])

/-- Fully split scalar CSR row 147484, above 1058749. -/
theorem row_147484 : ordinaryPi (FullData.A.row (147484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058749) := ⟨Elkies28.K28Z035.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147484 : Fin 149155) 1058749
    Elkies28.K28Z035.datum306.translatedRoot Elkies28.K28Z035.datum307.translatedRoot Elkies28.K28Z035.datum308.translatedRoot
    Elkies28.K28Z035.datum306.exponent Elkies28.K28Z035.datum307.exponent Elkies28.K28Z035.datum308.exponent
    Elkies28.K28Z035.datum306.root Elkies28.K28Z035.datum307.root Elkies28.K28Z035.datum308.root
    82723 82724 82725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum306 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum306 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum306 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum307 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum307 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum307 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum308 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum308 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum308 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147484) =
      [(82723, 2), (82724, 2), (82725, 2)])

/-- Fully split scalar CSR row 147485, above 1058753. -/
theorem row_147485 : ordinaryPi (FullData.A.row (147485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058753) := ⟨Elkies28.K28Z035.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147485 : Fin 149155) 1058753
    Elkies28.K28Z035.datum309.translatedRoot Elkies28.K28Z035.datum310.translatedRoot Elkies28.K28Z035.datum311.translatedRoot
    Elkies28.K28Z035.datum309.exponent Elkies28.K28Z035.datum310.exponent Elkies28.K28Z035.datum311.exponent
    Elkies28.K28Z035.datum309.root Elkies28.K28Z035.datum310.root Elkies28.K28Z035.datum311.root
    82726 82727 82728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum309 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum309 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum309 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum310 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum310 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum310 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum311 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum311 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum311 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147485) =
      [(82726, 2), (82727, 2), (82728, 2)])

/-- Fully split scalar CSR row 147486, above 1058773. -/
theorem row_147486 : ordinaryPi (FullData.A.row (147486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058773) := ⟨Elkies28.K28Z035.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147486 : Fin 149155) 1058773
    Elkies28.K28Z035.datum313.translatedRoot Elkies28.K28Z035.datum314.translatedRoot Elkies28.K28Z035.datum315.translatedRoot
    Elkies28.K28Z035.datum313.exponent Elkies28.K28Z035.datum314.exponent Elkies28.K28Z035.datum315.exponent
    Elkies28.K28Z035.datum313.root Elkies28.K28Z035.datum314.root Elkies28.K28Z035.datum315.root
    82730 82731 82732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum313 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum313 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum313 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum314 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum314 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum314 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum315 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum315 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum315 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147486) =
      [(82730, 2), (82731, 2), (82732, 2)])

/-- Fully split scalar CSR row 147487, above 1058803. -/
theorem row_147487 : ordinaryPi (FullData.A.row (147487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058803) := ⟨Elkies28.K28Z035.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147487 : Fin 149155) 1058803
    Elkies28.K28Z035.datum317.translatedRoot Elkies28.K28Z035.datum318.translatedRoot Elkies28.K28Z035.datum319.translatedRoot
    Elkies28.K28Z035.datum317.exponent Elkies28.K28Z035.datum318.exponent Elkies28.K28Z035.datum319.exponent
    Elkies28.K28Z035.datum317.root Elkies28.K28Z035.datum318.root Elkies28.K28Z035.datum319.root
    82734 82735 82736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum317 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum317 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum317 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum318 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum318 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum318 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum319 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum319 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum319 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147487) =
      [(82734, 2), (82735, 2), (82736, 2)])

/-- Fully split scalar CSR row 147488, above 1058983. -/
theorem row_147488 : ordinaryPi (FullData.A.row (147488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1058983) := ⟨Elkies28.K28Z035.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147488 : Fin 149155) 1058983
    Elkies28.K28Z035.datum323.translatedRoot Elkies28.K28Z035.datum324.translatedRoot Elkies28.K28Z035.datum325.translatedRoot
    Elkies28.K28Z035.datum323.exponent Elkies28.K28Z035.datum324.exponent Elkies28.K28Z035.datum325.exponent
    Elkies28.K28Z035.datum323.root Elkies28.K28Z035.datum324.root Elkies28.K28Z035.datum325.root
    82740 82741 82742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum323 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum323 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum323 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum324 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum324 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum324 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum325 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum325 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum325 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147488) =
      [(82740, 2), (82741, 2), (82742, 2)])

/-- Fully split scalar CSR row 147489, above 1059073. -/
theorem row_147489 : ordinaryPi (FullData.A.row (147489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1059073) := ⟨Elkies28.K28Z035.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147489 : Fin 149155) 1059073
    Elkies28.K28Z035.datum332.translatedRoot Elkies28.K28Z035.datum333.translatedRoot Elkies28.K28Z035.datum334.translatedRoot
    Elkies28.K28Z035.datum332.exponent Elkies28.K28Z035.datum333.exponent Elkies28.K28Z035.datum334.exponent
    Elkies28.K28Z035.datum332.root Elkies28.K28Z035.datum333.root Elkies28.K28Z035.datum334.root
    82749 82750 82751
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum332 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum332 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum332 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum333 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum333 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum333 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum334 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum334 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum334 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82751, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147489) =
      [(82749, 2), (82750, 2), (82751, 2)])

/-- Fully split scalar CSR row 147490, above 1059217. -/
theorem row_147490 : ordinaryPi (FullData.A.row (147490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1059217) := ⟨Elkies28.K28Z035.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147490 : Fin 149155) 1059217
    Elkies28.K28Z035.datum338.translatedRoot Elkies28.K28Z035.datum339.translatedRoot Elkies28.K28Z035.datum340.translatedRoot
    Elkies28.K28Z035.datum338.exponent Elkies28.K28Z035.datum339.exponent Elkies28.K28Z035.datum340.exponent
    Elkies28.K28Z035.datum338.root Elkies28.K28Z035.datum339.root Elkies28.K28Z035.datum340.root
    82755 82756 82757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum338 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum338 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum338 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum339 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum339 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum339 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum340 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum340 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum340 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147490) =
      [(82755, 2), (82756, 2), (82757, 2)])

/-- Fully split scalar CSR row 147491, above 1059221. -/
theorem row_147491 : ordinaryPi (FullData.A.row (147491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1059221) := ⟨Elkies28.K28Z035.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147491 : Fin 149155) 1059221
    Elkies28.K28Z035.datum341.translatedRoot Elkies28.K28Z035.datum342.translatedRoot Elkies28.K28Z035.datum343.translatedRoot
    Elkies28.K28Z035.datum341.exponent Elkies28.K28Z035.datum342.exponent Elkies28.K28Z035.datum343.exponent
    Elkies28.K28Z035.datum341.root Elkies28.K28Z035.datum342.root Elkies28.K28Z035.datum343.root
    82758 82759 82760
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum341 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum341 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum341 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum342 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum342 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum342 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum343 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum343 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum343 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82760, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147491) =
      [(82758, 2), (82759, 2), (82760, 2)])

/-- Fully split scalar CSR row 147492, above 1059251. -/
theorem row_147492 : ordinaryPi (FullData.A.row (147492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1059251) := ⟨Elkies28.K28Z035.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147492 : Fin 149155) 1059251
    Elkies28.K28Z035.datum344.translatedRoot Elkies28.K28Z035.datum345.translatedRoot Elkies28.K28Z035.datum346.translatedRoot
    Elkies28.K28Z035.datum344.exponent Elkies28.K28Z035.datum345.exponent Elkies28.K28Z035.datum346.exponent
    Elkies28.K28Z035.datum344.root Elkies28.K28Z035.datum345.root Elkies28.K28Z035.datum346.root
    82761 82762 82763
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum344 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum344 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum344 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum345 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum345 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum345 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum346 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum346 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum346 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82763, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147492) =
      [(82761, 2), (82762, 2), (82763, 2)])

/-- Fully split scalar CSR row 147493, above 1059257. -/
theorem row_147493 : ordinaryPi (FullData.A.row (147493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1059257) := ⟨Elkies28.K28Z035.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147493 : Fin 149155) 1059257
    Elkies28.K28Z035.datum347.translatedRoot Elkies28.K28Z035.datum348.translatedRoot Elkies28.K28Z035.datum349.translatedRoot
    Elkies28.K28Z035.datum347.exponent Elkies28.K28Z035.datum348.exponent Elkies28.K28Z035.datum349.exponent
    Elkies28.K28Z035.datum347.root Elkies28.K28Z035.datum348.root Elkies28.K28Z035.datum349.root
    82764 82765 82766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum347 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum347 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum347 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum348 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum348 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum348 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum349 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum349 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum349 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147493) =
      [(82764, 2), (82765, 2), (82766, 2)])

/-- Fully split scalar CSR row 147494, above 1059263. -/
theorem row_147494 : ordinaryPi (FullData.A.row (147494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1059263) := ⟨Elkies28.K28Z035.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147494 : Fin 149155) 1059263
    Elkies28.K28Z035.datum351.translatedRoot Elkies28.K28Z035.datum352.translatedRoot Elkies28.K28Z035.datum353.translatedRoot
    Elkies28.K28Z035.datum351.exponent Elkies28.K28Z035.datum352.exponent Elkies28.K28Z035.datum353.exponent
    Elkies28.K28Z035.datum351.root Elkies28.K28Z035.datum352.root Elkies28.K28Z035.datum353.root
    82768 82769 82770
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum351 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum351 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum351 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum352 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum352 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum352 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum353 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum353 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum353 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82770, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147494) =
      [(82768, 2), (82769, 2), (82770, 2)])

/-- Fully split scalar CSR row 147495, above 1059323. -/
theorem row_147495 : ordinaryPi (FullData.A.row (147495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1059323) := ⟨Elkies28.K28Z035.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147495 : Fin 149155) 1059323
    Elkies28.K28Z035.datum357.translatedRoot Elkies28.K28Z035.datum358.translatedRoot Elkies28.K28Z035.datum359.translatedRoot
    Elkies28.K28Z035.datum357.exponent Elkies28.K28Z035.datum358.exponent Elkies28.K28Z035.datum359.exponent
    Elkies28.K28Z035.datum357.root Elkies28.K28Z035.datum358.root Elkies28.K28Z035.datum359.root
    82774 82775 82776
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum357 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum357 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum357 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum358 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum358 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum358 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum359 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum359 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum359 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82776, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147495) =
      [(82774, 2), (82775, 2), (82776, 2)])

/-- Fully split scalar CSR row 147496, above 1059349. -/
theorem row_147496 : ordinaryPi (FullData.A.row (147496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1059349) := ⟨Elkies28.K28Z035.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147496 : Fin 149155) 1059349
    Elkies28.K28Z035.datum361.translatedRoot Elkies28.K28Z035.datum362.translatedRoot Elkies28.K28Z035.datum363.translatedRoot
    Elkies28.K28Z035.datum361.exponent Elkies28.K28Z035.datum362.exponent Elkies28.K28Z035.datum363.exponent
    Elkies28.K28Z035.datum361.root Elkies28.K28Z035.datum362.root Elkies28.K28Z035.datum363.root
    82778 82779 82780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum361 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum361 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum361 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum362 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum362 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum362 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum363 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum363 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum363 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147496) =
      [(82778, 2), (82779, 2), (82780, 2)])

/-- Fully split scalar CSR row 147497, above 1059547. -/
theorem row_147497 : ordinaryPi (FullData.A.row (147497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1059547) := ⟨Elkies28.K28Z035.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147497 : Fin 149155) 1059547
    Elkies28.K28Z035.datum369.translatedRoot Elkies28.K28Z035.datum370.translatedRoot Elkies28.K28Z035.datum371.translatedRoot
    Elkies28.K28Z035.datum369.exponent Elkies28.K28Z035.datum370.exponent Elkies28.K28Z035.datum371.exponent
    Elkies28.K28Z035.datum369.root Elkies28.K28Z035.datum370.root Elkies28.K28Z035.datum371.root
    82786 82787 82788
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum369 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum369 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum369 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum370 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum370 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum370 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum371 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum371 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum371 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82788, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147497) =
      [(82786, 2), (82787, 2), (82788, 2)])

/-- Fully split scalar CSR row 147498, above 1059671. -/
theorem row_147498 : ordinaryPi (FullData.A.row (147498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1059671) := ⟨Elkies28.K28Z035.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147498 : Fin 149155) 1059671
    Elkies28.K28Z035.datum374.translatedRoot Elkies28.K28Z035.datum375.translatedRoot Elkies28.K28Z035.datum376.translatedRoot
    Elkies28.K28Z035.datum374.exponent Elkies28.K28Z035.datum375.exponent Elkies28.K28Z035.datum376.exponent
    Elkies28.K28Z035.datum374.root Elkies28.K28Z035.datum375.root Elkies28.K28Z035.datum376.root
    82791 82792 82793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum374 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum374 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum374 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum375 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum375 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum375 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum376 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum376 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum376 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147498) =
      [(82791, 2), (82792, 2), (82793, 2)])

/-- Fully split scalar CSR row 147499, above 1059713. -/
theorem row_147499 : ordinaryPi (FullData.A.row (147499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1059713) := ⟨Elkies28.K28Z035.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147499 : Fin 149155) 1059713
    Elkies28.K28Z035.datum380.translatedRoot Elkies28.K28Z035.datum381.translatedRoot Elkies28.K28Z035.datum382.translatedRoot
    Elkies28.K28Z035.datum380.exponent Elkies28.K28Z035.datum381.exponent Elkies28.K28Z035.datum382.exponent
    Elkies28.K28Z035.datum380.root Elkies28.K28Z035.datum381.root Elkies28.K28Z035.datum382.root
    82797 82798 82799
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum380 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum380 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum380 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum381 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum381 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum381 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum382 ∈ Elkies28.K28C413.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum382 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum382 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82799, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147499) =
      [(82797, 2), (82798, 2), (82799, 2)])

/-- Fully split scalar CSR row 147500, above 1059893. -/
theorem row_147500 : ordinaryPi (FullData.A.row (147500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1059893) := ⟨Elkies28.K28Z035.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147500 : Fin 149155) 1059893
    Elkies28.K28Z035.datum391.translatedRoot Elkies28.K28Z035.datum392.translatedRoot Elkies28.K28Z035.datum393.translatedRoot
    Elkies28.K28Z035.datum391.exponent Elkies28.K28Z035.datum392.exponent Elkies28.K28Z035.datum393.exponent
    Elkies28.K28Z035.datum391.root Elkies28.K28Z035.datum392.root Elkies28.K28Z035.datum393.root
    82808 82809 82810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum391 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum391 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum391 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum392 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum392 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum392 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum393 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum393 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum393 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147500) =
      [(82808, 2), (82809, 2), (82810, 2)])

/-- Fully split scalar CSR row 147501, above 1060043. -/
theorem row_147501 : ordinaryPi (FullData.A.row (147501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1060043) := ⟨Elkies28.K28Z035.datum401.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147501 : Fin 149155) 1060043
    Elkies28.K28Z035.datum401.translatedRoot Elkies28.K28Z035.datum402.translatedRoot Elkies28.K28Z035.datum403.translatedRoot
    Elkies28.K28Z035.datum401.exponent Elkies28.K28Z035.datum402.exponent Elkies28.K28Z035.datum403.exponent
    Elkies28.K28Z035.datum401.root Elkies28.K28Z035.datum402.root Elkies28.K28Z035.datum403.root
    82818 82819 82820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum401 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum401 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum401 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum402 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum402 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum402 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum403 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum403 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum403 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147501) =
      [(82818, 2), (82819, 2), (82820, 2)])

/-- Fully split scalar CSR row 147502, above 1060237. -/
theorem row_147502 : ordinaryPi (FullData.A.row (147502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1060237) := ⟨Elkies28.K28Z035.datum411.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147502 : Fin 149155) 1060237
    Elkies28.K28Z035.datum411.translatedRoot Elkies28.K28Z035.datum412.translatedRoot Elkies28.K28Z035.datum413.translatedRoot
    Elkies28.K28Z035.datum411.exponent Elkies28.K28Z035.datum412.exponent Elkies28.K28Z035.datum413.exponent
    Elkies28.K28Z035.datum411.root Elkies28.K28Z035.datum412.root Elkies28.K28Z035.datum413.root
    82828 82829 82830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum411 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum411 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum411 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum412 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum412 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum412 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum413 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum413 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum413 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147502) =
      [(82828, 2), (82829, 2), (82830, 2)])

/-- Fully split scalar CSR row 147503, above 1060361. -/
theorem row_147503 : ordinaryPi (FullData.A.row (147503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1060361) := ⟨Elkies28.K28Z035.datum421.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147503 : Fin 149155) 1060361
    Elkies28.K28Z035.datum421.translatedRoot Elkies28.K28Z035.datum422.translatedRoot Elkies28.K28Z035.datum423.translatedRoot
    Elkies28.K28Z035.datum421.exponent Elkies28.K28Z035.datum422.exponent Elkies28.K28Z035.datum423.exponent
    Elkies28.K28Z035.datum421.root Elkies28.K28Z035.datum422.root Elkies28.K28Z035.datum423.root
    82838 82839 82840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum421 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum421 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum421 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum422 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum422 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum422 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum423 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum423 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum423 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147503) =
      [(82838, 2), (82839, 2), (82840, 2)])

/-- Fully split scalar CSR row 147504, above 1060391. -/
theorem row_147504 : ordinaryPi (FullData.A.row (147504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1060391) := ⟨Elkies28.K28Z035.datum425.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147504 : Fin 149155) 1060391
    Elkies28.K28Z035.datum425.translatedRoot Elkies28.K28Z035.datum426.translatedRoot Elkies28.K28Z035.datum427.translatedRoot
    Elkies28.K28Z035.datum425.exponent Elkies28.K28Z035.datum426.exponent Elkies28.K28Z035.datum427.exponent
    Elkies28.K28Z035.datum425.root Elkies28.K28Z035.datum426.root Elkies28.K28Z035.datum427.root
    82842 82843 82844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum425 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum425 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum425 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum426 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum426 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum426 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum427 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum427 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum427 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147504) =
      [(82842, 2), (82843, 2), (82844, 2)])

/-- Fully split scalar CSR row 147505, above 1060427. -/
theorem row_147505 : ordinaryPi (FullData.A.row (147505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1060427) := ⟨Elkies28.K28Z035.datum430.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147505 : Fin 149155) 1060427
    Elkies28.K28Z035.datum430.translatedRoot Elkies28.K28Z035.datum431.translatedRoot Elkies28.K28Z035.datum432.translatedRoot
    Elkies28.K28Z035.datum430.exponent Elkies28.K28Z035.datum431.exponent Elkies28.K28Z035.datum432.exponent
    Elkies28.K28Z035.datum430.root Elkies28.K28Z035.datum431.root Elkies28.K28Z035.datum432.root
    82847 82848 82849
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum430 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum430 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum430 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum431 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum431 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum431 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum432 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum432 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum432 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82849, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147505) =
      [(82847, 2), (82848, 2), (82849, 2)])

/-- Fully split scalar CSR row 147506, above 1060441. -/
theorem row_147506 : ordinaryPi (FullData.A.row (147506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1060441) := ⟨Elkies28.K28Z035.datum433.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147506 : Fin 149155) 1060441
    Elkies28.K28Z035.datum433.translatedRoot Elkies28.K28Z035.datum434.translatedRoot Elkies28.K28Z035.datum435.translatedRoot
    Elkies28.K28Z035.datum433.exponent Elkies28.K28Z035.datum434.exponent Elkies28.K28Z035.datum435.exponent
    Elkies28.K28Z035.datum433.root Elkies28.K28Z035.datum434.root Elkies28.K28Z035.datum435.root
    82850 82851 82852
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum433 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum433 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum433 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum434 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum434 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum434 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum435 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum435 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum435 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82852, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147506) =
      [(82850, 2), (82851, 2), (82852, 2)])

/-- Fully split scalar CSR row 147507, above 1060721. -/
theorem row_147507 : ordinaryPi (FullData.A.row (147507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1060721) := ⟨Elkies28.K28Z035.datum446.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147507 : Fin 149155) 1060721
    Elkies28.K28Z035.datum446.translatedRoot Elkies28.K28Z035.datum447.translatedRoot Elkies28.K28Z035.datum448.translatedRoot
    Elkies28.K28Z035.datum446.exponent Elkies28.K28Z035.datum447.exponent Elkies28.K28Z035.datum448.exponent
    Elkies28.K28Z035.datum446.root Elkies28.K28Z035.datum447.root Elkies28.K28Z035.datum448.root
    82863 82864 82865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum446 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum446 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum446 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum447 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum447 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum447 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum448 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum448 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum448 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147507) =
      [(82863, 2), (82864, 2), (82865, 2)])

/-- Fully split scalar CSR row 147508, above 1060747. -/
theorem row_147508 : ordinaryPi (FullData.A.row (147508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1060747) := ⟨Elkies28.K28Z035.datum450.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147508 : Fin 149155) 1060747
    Elkies28.K28Z035.datum450.translatedRoot Elkies28.K28Z035.datum451.translatedRoot Elkies28.K28Z035.datum452.translatedRoot
    Elkies28.K28Z035.datum450.exponent Elkies28.K28Z035.datum451.exponent Elkies28.K28Z035.datum452.exponent
    Elkies28.K28Z035.datum450.root Elkies28.K28Z035.datum451.root Elkies28.K28Z035.datum452.root
    82867 82868 82869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum450 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum450 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum450 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum451 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum451 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum451 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum452 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum452 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum452 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147508) =
      [(82867, 2), (82868, 2), (82869, 2)])

/-- Fully split scalar CSR row 147509, above 1060949. -/
theorem row_147509 : ordinaryPi (FullData.A.row (147509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1060949) := ⟨Elkies28.K28Z035.datum457.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147509 : Fin 149155) 1060949
    Elkies28.K28Z035.datum457.translatedRoot Elkies28.K28Z035.datum458.translatedRoot Elkies28.K28Z035.datum459.translatedRoot
    Elkies28.K28Z035.datum457.exponent Elkies28.K28Z035.datum458.exponent Elkies28.K28Z035.datum459.exponent
    Elkies28.K28Z035.datum457.root Elkies28.K28Z035.datum458.root Elkies28.K28Z035.datum459.root
    82874 82875 82876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum457 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum457 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum457 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum458 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum458 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum458 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum459 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum459 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum459 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147509) =
      [(82874, 2), (82875, 2), (82876, 2)])

/-- Fully split scalar CSR row 147510, above 1060963. -/
theorem row_147510 : ordinaryPi (FullData.A.row (147510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1060963) := ⟨Elkies28.K28Z035.datum460.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147510 : Fin 149155) 1060963
    Elkies28.K28Z035.datum460.translatedRoot Elkies28.K28Z035.datum461.translatedRoot Elkies28.K28Z035.datum462.translatedRoot
    Elkies28.K28Z035.datum460.exponent Elkies28.K28Z035.datum461.exponent Elkies28.K28Z035.datum462.exponent
    Elkies28.K28Z035.datum460.root Elkies28.K28Z035.datum461.root Elkies28.K28Z035.datum462.root
    82877 82878 82879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum460 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum460 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum460 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum461 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum461 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum461 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum462 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum462 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum462 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147510) =
      [(82877, 2), (82878, 2), (82879, 2)])

/-- Fully split scalar CSR row 147511, above 1060981. -/
theorem row_147511 : ordinaryPi (FullData.A.row (147511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1060981) := ⟨Elkies28.K28Z035.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147511 : Fin 149155) 1060981
    Elkies28.K28Z035.datum463.translatedRoot Elkies28.K28Z035.datum464.translatedRoot Elkies28.K28Z035.datum465.translatedRoot
    Elkies28.K28Z035.datum463.exponent Elkies28.K28Z035.datum464.exponent Elkies28.K28Z035.datum465.exponent
    Elkies28.K28Z035.datum463.root Elkies28.K28Z035.datum464.root Elkies28.K28Z035.datum465.root
    82880 82881 82882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum463 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum463 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum463 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum464 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum464 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum464 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum465 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum465 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum465 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147511) =
      [(82880, 2), (82881, 2), (82882, 2)])

/-- Fully split scalar CSR row 147512, above 1061149. -/
theorem row_147512 : ordinaryPi (FullData.A.row (147512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1061149) := ⟨Elkies28.K28Z035.datum478.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147512 : Fin 149155) 1061149
    Elkies28.K28Z035.datum478.translatedRoot Elkies28.K28Z035.datum479.translatedRoot Elkies28.K28Z035.datum480.translatedRoot
    Elkies28.K28Z035.datum478.exponent Elkies28.K28Z035.datum479.exponent Elkies28.K28Z035.datum480.exponent
    Elkies28.K28Z035.datum478.root Elkies28.K28Z035.datum479.root Elkies28.K28Z035.datum480.root
    82895 82896 82897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum478 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum478 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum478 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum479 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum479 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum479 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum480 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum480 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum480 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147512) =
      [(82895, 2), (82896, 2), (82897, 2)])

/-- Fully split scalar CSR row 147513, above 1061189. -/
theorem row_147513 : ordinaryPi (FullData.A.row (147513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1061189) := ⟨Elkies28.K28Z035.datum482.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147513 : Fin 149155) 1061189
    Elkies28.K28Z035.datum482.translatedRoot Elkies28.K28Z035.datum483.translatedRoot Elkies28.K28Z035.datum484.translatedRoot
    Elkies28.K28Z035.datum482.exponent Elkies28.K28Z035.datum483.exponent Elkies28.K28Z035.datum484.exponent
    Elkies28.K28Z035.datum482.root Elkies28.K28Z035.datum483.root Elkies28.K28Z035.datum484.root
    82899 82900 82901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum482 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum482 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum482 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum483 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum483 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum483 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum484 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum484 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum484 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147513) =
      [(82899, 2), (82900, 2), (82901, 2)])

/-- Fully split scalar CSR row 147514, above 1061287. -/
theorem row_147514 : ordinaryPi (FullData.A.row (147514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1061287) := ⟨Elkies28.K28Z035.datum488.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147514 : Fin 149155) 1061287
    Elkies28.K28Z035.datum488.translatedRoot Elkies28.K28Z035.datum489.translatedRoot Elkies28.K28Z035.datum490.translatedRoot
    Elkies28.K28Z035.datum488.exponent Elkies28.K28Z035.datum489.exponent Elkies28.K28Z035.datum490.exponent
    Elkies28.K28Z035.datum488.root Elkies28.K28Z035.datum489.root Elkies28.K28Z035.datum490.root
    82905 82906 82907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum488 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum488 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum488 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum489 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum489 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum489 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum490 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum490 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum490 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147514) =
      [(82905, 2), (82906, 2), (82907, 2)])

/-- Fully split scalar CSR row 147515, above 1061317. -/
theorem row_147515 : ordinaryPi (FullData.A.row (147515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1061317) := ⟨Elkies28.K28Z035.datum492.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147515 : Fin 149155) 1061317
    Elkies28.K28Z035.datum492.translatedRoot Elkies28.K28Z035.datum493.translatedRoot Elkies28.K28Z035.datum494.translatedRoot
    Elkies28.K28Z035.datum492.exponent Elkies28.K28Z035.datum493.exponent Elkies28.K28Z035.datum494.exponent
    Elkies28.K28Z035.datum492.root Elkies28.K28Z035.datum493.root Elkies28.K28Z035.datum494.root
    82909 82910 82911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum492 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum492 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum492 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum493 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum493 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum493 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum494 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum494 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum494 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147515) =
      [(82909, 2), (82910, 2), (82911, 2)])

/-- Fully split scalar CSR row 147516, above 1061377. -/
theorem row_147516 : ordinaryPi (FullData.A.row (147516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1061377) := ⟨Elkies28.K28Z035.datum497.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147516 : Fin 149155) 1061377
    Elkies28.K28Z035.datum497.translatedRoot Elkies28.K28Z035.datum498.translatedRoot Elkies28.K28Z035.datum499.translatedRoot
    Elkies28.K28Z035.datum497.exponent Elkies28.K28Z035.datum498.exponent Elkies28.K28Z035.datum499.exponent
    Elkies28.K28Z035.datum497.root Elkies28.K28Z035.datum498.root Elkies28.K28Z035.datum499.root
    82914 82915 82916
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum497 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum497 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum497 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum498 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum498 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum498 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum499 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum499 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum499 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82916, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147516) =
      [(82914, 2), (82915, 2), (82916, 2)])

/-- Fully split scalar CSR row 147517, above 1061393. -/
theorem row_147517 : ordinaryPi (FullData.A.row (147517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1061393) := ⟨Elkies28.K28Z035.datum500.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147517 : Fin 149155) 1061393
    Elkies28.K28Z035.datum500.translatedRoot Elkies28.K28Z035.datum501.translatedRoot Elkies28.K28Z035.datum502.translatedRoot
    Elkies28.K28Z035.datum500.exponent Elkies28.K28Z035.datum501.exponent Elkies28.K28Z035.datum502.exponent
    Elkies28.K28Z035.datum500.root Elkies28.K28Z035.datum501.root Elkies28.K28Z035.datum502.root
    82917 82918 82919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum500 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum500 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum500 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum501 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum501 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum501 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum502 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum502 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum502 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147517) =
      [(82917, 2), (82918, 2), (82919, 2)])

/-- Fully split scalar CSR row 147518, above 1061407. -/
theorem row_147518 : ordinaryPi (FullData.A.row (147518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1061407) := ⟨Elkies28.K28Z035.datum503.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147518 : Fin 149155) 1061407
    Elkies28.K28Z035.datum503.translatedRoot Elkies28.K28Z035.datum504.translatedRoot Elkies28.K28Z035.datum505.translatedRoot
    Elkies28.K28Z035.datum503.exponent Elkies28.K28Z035.datum504.exponent Elkies28.K28Z035.datum505.exponent
    Elkies28.K28Z035.datum503.root Elkies28.K28Z035.datum504.root Elkies28.K28Z035.datum505.root
    82920 82921 82922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum503 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum503 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum503 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum504 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum504 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum504 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum505 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum505 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum505 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147518) =
      [(82920, 2), (82921, 2), (82922, 2)])

/-- Fully split scalar CSR row 147519, above 1061623. -/
theorem row_147519 : ordinaryPi (FullData.A.row (147519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1061623) := ⟨Elkies28.K28Z035.datum516.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147519 : Fin 149155) 1061623
    Elkies28.K28Z035.datum516.translatedRoot Elkies28.K28Z035.datum517.translatedRoot Elkies28.K28Z035.datum518.translatedRoot
    Elkies28.K28Z035.datum516.exponent Elkies28.K28Z035.datum517.exponent Elkies28.K28Z035.datum518.exponent
    Elkies28.K28Z035.datum516.root Elkies28.K28Z035.datum517.root Elkies28.K28Z035.datum518.root
    82933 82934 82935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum516 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum516 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum516 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum517 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum517 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum517 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum518 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum518 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum518 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147519) =
      [(82933, 2), (82934, 2), (82935, 2)])

/-- Fully split scalar CSR row 147520, above 1061629. -/
theorem row_147520 : ordinaryPi (FullData.A.row (147520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1061629) := ⟨Elkies28.K28Z035.datum519.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147520 : Fin 149155) 1061629
    Elkies28.K28Z035.datum519.translatedRoot Elkies28.K28Z035.datum520.translatedRoot Elkies28.K28Z035.datum521.translatedRoot
    Elkies28.K28Z035.datum519.exponent Elkies28.K28Z035.datum520.exponent Elkies28.K28Z035.datum521.exponent
    Elkies28.K28Z035.datum519.root Elkies28.K28Z035.datum520.root Elkies28.K28Z035.datum521.root
    82936 82937 82938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum519 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum519 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum519 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum520 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum520 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum520 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum521 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum521 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum521 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147520) =
      [(82936, 2), (82937, 2), (82938, 2)])

/-- Fully split scalar CSR row 147521, above 1061759. -/
theorem row_147521 : ordinaryPi (FullData.A.row (147521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1061759) := ⟨Elkies28.K28Z035.datum527.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147521 : Fin 149155) 1061759
    Elkies28.K28Z035.datum527.translatedRoot Elkies28.K28Z035.datum528.translatedRoot Elkies28.K28Z035.datum529.translatedRoot
    Elkies28.K28Z035.datum527.exponent Elkies28.K28Z035.datum528.exponent Elkies28.K28Z035.datum529.exponent
    Elkies28.K28Z035.datum527.root Elkies28.K28Z035.datum528.root Elkies28.K28Z035.datum529.root
    82944 82945 82946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum527 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum527 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum527 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum528 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum528 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum528 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum529 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum529 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum529 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147521) =
      [(82944, 2), (82945, 2), (82946, 2)])

/-- Fully split scalar CSR row 147522, above 1061911. -/
theorem row_147522 : ordinaryPi (FullData.A.row (147522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1061911) := ⟨Elkies28.K28Z035.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147522 : Fin 149155) 1061911
    Elkies28.K28Z035.datum537.translatedRoot Elkies28.K28Z035.datum538.translatedRoot Elkies28.K28Z035.datum539.translatedRoot
    Elkies28.K28Z035.datum537.exponent Elkies28.K28Z035.datum538.exponent Elkies28.K28Z035.datum539.exponent
    Elkies28.K28Z035.datum537.root Elkies28.K28Z035.datum538.root Elkies28.K28Z035.datum539.root
    82954 82955 82956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum537 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum537 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum537 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum538 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum538 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum538 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum539 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum539 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum539 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147522) =
      [(82954, 2), (82955, 2), (82956, 2)])

/-- Fully split scalar CSR row 147523, above 1061959. -/
theorem row_147523 : ordinaryPi (FullData.A.row (147523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1061959) := ⟨Elkies28.K28Z035.datum540.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147523 : Fin 149155) 1061959
    Elkies28.K28Z035.datum540.translatedRoot Elkies28.K28Z035.datum541.translatedRoot Elkies28.K28Z035.datum542.translatedRoot
    Elkies28.K28Z035.datum540.exponent Elkies28.K28Z035.datum541.exponent Elkies28.K28Z035.datum542.exponent
    Elkies28.K28Z035.datum540.root Elkies28.K28Z035.datum541.root Elkies28.K28Z035.datum542.root
    82957 82958 82959
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum540 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum540 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum540 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum541 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum541 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum541 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum542 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum542 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum542 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82959, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147523) =
      [(82957, 2), (82958, 2), (82959, 2)])

/-- Fully split scalar CSR row 147524, above 1062001. -/
theorem row_147524 : ordinaryPi (FullData.A.row (147524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1062001) := ⟨Elkies28.K28Z035.datum544.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147524 : Fin 149155) 1062001
    Elkies28.K28Z035.datum544.translatedRoot Elkies28.K28Z035.datum545.translatedRoot Elkies28.K28Z035.datum546.translatedRoot
    Elkies28.K28Z035.datum544.exponent Elkies28.K28Z035.datum545.exponent Elkies28.K28Z035.datum546.exponent
    Elkies28.K28Z035.datum544.root Elkies28.K28Z035.datum545.root Elkies28.K28Z035.datum546.root
    82961 82962 82963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum544 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum544 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum544 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum545 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum545 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum545 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum546 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum546 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum546 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147524) =
      [(82961, 2), (82962, 2), (82963, 2)])

/-- Fully split scalar CSR row 147525, above 1062073. -/
theorem row_147525 : ordinaryPi (FullData.A.row (147525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1062073) := ⟨Elkies28.K28Z035.datum548.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147525 : Fin 149155) 1062073
    Elkies28.K28Z035.datum548.translatedRoot Elkies28.K28Z035.datum549.translatedRoot Elkies28.K28Z035.datum550.translatedRoot
    Elkies28.K28Z035.datum548.exponent Elkies28.K28Z035.datum549.exponent Elkies28.K28Z035.datum550.exponent
    Elkies28.K28Z035.datum548.root Elkies28.K28Z035.datum549.root Elkies28.K28Z035.datum550.root
    82965 82966 82967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum548 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum548 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum548 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum549 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum549 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum549 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum550 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum550 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum550 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147525) =
      [(82965, 2), (82966, 2), (82967, 2)])

/-- Fully split scalar CSR row 147526, above 1062197. -/
theorem row_147526 : ordinaryPi (FullData.A.row (147526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1062197) := ⟨Elkies28.K28Z035.datum553.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147526 : Fin 149155) 1062197
    Elkies28.K28Z035.datum553.translatedRoot Elkies28.K28Z035.datum554.translatedRoot Elkies28.K28Z035.datum555.translatedRoot
    Elkies28.K28Z035.datum553.exponent Elkies28.K28Z035.datum554.exponent Elkies28.K28Z035.datum555.exponent
    Elkies28.K28Z035.datum553.root Elkies28.K28Z035.datum554.root Elkies28.K28Z035.datum555.root
    82970 82971 82972
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum553 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum553 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum553 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum554 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum554 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum554 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum555 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum555 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum555 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82972, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147526) =
      [(82970, 2), (82971, 2), (82972, 2)])

/-- Fully split scalar CSR row 147527, above 1062251. -/
theorem row_147527 : ordinaryPi (FullData.A.row (147527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1062251) := ⟨Elkies28.K28Z035.datum556.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147527 : Fin 149155) 1062251
    Elkies28.K28Z035.datum556.translatedRoot Elkies28.K28Z035.datum557.translatedRoot Elkies28.K28Z035.datum558.translatedRoot
    Elkies28.K28Z035.datum556.exponent Elkies28.K28Z035.datum557.exponent Elkies28.K28Z035.datum558.exponent
    Elkies28.K28Z035.datum556.root Elkies28.K28Z035.datum557.root Elkies28.K28Z035.datum558.root
    82973 82974 82975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum556 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum556 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum556 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum557 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum557 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum557 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum558 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum558 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum558 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147527) =
      [(82973, 2), (82974, 2), (82975, 2)])

/-- Fully split scalar CSR row 147528, above 1062379. -/
theorem row_147528 : ordinaryPi (FullData.A.row (147528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1062379) := ⟨Elkies28.K28Z035.datum564.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147528 : Fin 149155) 1062379
    Elkies28.K28Z035.datum564.translatedRoot Elkies28.K28Z035.datum565.translatedRoot Elkies28.K28Z035.datum566.translatedRoot
    Elkies28.K28Z035.datum564.exponent Elkies28.K28Z035.datum565.exponent Elkies28.K28Z035.datum566.exponent
    Elkies28.K28Z035.datum564.root Elkies28.K28Z035.datum565.root Elkies28.K28Z035.datum566.root
    82981 82982 82983
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum564 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum564 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum564 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum565 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum565 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum565 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum566 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum566 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum566 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82983, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147528) =
      [(82981, 2), (82982, 2), (82983, 2)])

/-- Fully split scalar CSR row 147529, above 1062599. -/
theorem row_147529 : ordinaryPi (FullData.A.row (147529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1062599) := ⟨Elkies28.K28Z035.datum574.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147529 : Fin 149155) 1062599
    Elkies28.K28Z035.datum574.translatedRoot Elkies28.K28Z035.datum575.translatedRoot Elkies28.K28Z035.datum576.translatedRoot
    Elkies28.K28Z035.datum574.exponent Elkies28.K28Z035.datum575.exponent Elkies28.K28Z035.datum576.exponent
    Elkies28.K28Z035.datum574.root Elkies28.K28Z035.datum575.root Elkies28.K28Z035.datum576.root
    82991 82992 82993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum574 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum574 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum574 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum575 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum575 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum575 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum576 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum576 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum576 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147529) =
      [(82991, 2), (82992, 2), (82993, 2)])

/-- Fully split scalar CSR row 147530, above 1062697. -/
theorem row_147530 : ordinaryPi (FullData.A.row (147530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1062697) := ⟨Elkies28.K28Z035.datum581.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147530 : Fin 149155) 1062697
    Elkies28.K28Z035.datum581.translatedRoot Elkies28.K28Z035.datum582.translatedRoot Elkies28.K28Z035.datum583.translatedRoot
    Elkies28.K28Z035.datum581.exponent Elkies28.K28Z035.datum582.exponent Elkies28.K28Z035.datum583.exponent
    Elkies28.K28Z035.datum581.root Elkies28.K28Z035.datum582.root Elkies28.K28Z035.datum583.root
    82998 82999 83000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum581 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum581 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum581 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum582 ∈ Elkies28.K28C414.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum582 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum582 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum583 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum583 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum583 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147530) =
      [(82998, 2), (82999, 2), (83000, 2)])

/-- Fully split scalar CSR row 147531, above 1062701. -/
theorem row_147531 : ordinaryPi (FullData.A.row (147531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1062701) := ⟨Elkies28.K28Z035.datum584.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147531 : Fin 149155) 1062701
    Elkies28.K28Z035.datum584.translatedRoot Elkies28.K28Z035.datum585.translatedRoot Elkies28.K28Z035.datum586.translatedRoot
    Elkies28.K28Z035.datum584.exponent Elkies28.K28Z035.datum585.exponent Elkies28.K28Z035.datum586.exponent
    Elkies28.K28Z035.datum584.root Elkies28.K28Z035.datum585.root Elkies28.K28Z035.datum586.root
    83001 83002 83003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum584 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum584 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum584 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum585 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum585 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum585 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum586 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum586 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum586 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147531) =
      [(83001, 2), (83002, 2), (83003, 2)])

/-- Fully split scalar CSR row 147532, above 1062731. -/
theorem row_147532 : ordinaryPi (FullData.A.row (147532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1062731) := ⟨Elkies28.K28Z035.datum587.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147532 : Fin 149155) 1062731
    Elkies28.K28Z035.datum587.translatedRoot Elkies28.K28Z035.datum588.translatedRoot Elkies28.K28Z035.datum589.translatedRoot
    Elkies28.K28Z035.datum587.exponent Elkies28.K28Z035.datum588.exponent Elkies28.K28Z035.datum589.exponent
    Elkies28.K28Z035.datum587.root Elkies28.K28Z035.datum588.root Elkies28.K28Z035.datum589.root
    83004 83005 83006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum587 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum587 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum587 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum588 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum588 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum588 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum589 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum589 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum589 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147532) =
      [(83004, 2), (83005, 2), (83006, 2)])

/-- Fully split scalar CSR row 147533, above 1062779. -/
theorem row_147533 : ordinaryPi (FullData.A.row (147533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1062779) := ⟨Elkies28.K28Z035.datum590.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147533 : Fin 149155) 1062779
    Elkies28.K28Z035.datum590.translatedRoot Elkies28.K28Z035.datum591.translatedRoot Elkies28.K28Z035.datum592.translatedRoot
    Elkies28.K28Z035.datum590.exponent Elkies28.K28Z035.datum591.exponent Elkies28.K28Z035.datum592.exponent
    Elkies28.K28Z035.datum590.root Elkies28.K28Z035.datum591.root Elkies28.K28Z035.datum592.root
    83007 83008 83009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum590 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum590 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum590 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum591 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum591 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum591 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum592 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum592 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum592 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147533) =
      [(83007, 2), (83008, 2), (83009, 2)])

/-- Fully split scalar CSR row 147534, above 1062793. -/
theorem row_147534 : ordinaryPi (FullData.A.row (147534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1062793) := ⟨Elkies28.K28Z035.datum594.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147534 : Fin 149155) 1062793
    Elkies28.K28Z035.datum594.translatedRoot Elkies28.K28Z035.datum595.translatedRoot Elkies28.K28Z035.datum596.translatedRoot
    Elkies28.K28Z035.datum594.exponent Elkies28.K28Z035.datum595.exponent Elkies28.K28Z035.datum596.exponent
    Elkies28.K28Z035.datum594.root Elkies28.K28Z035.datum595.root Elkies28.K28Z035.datum596.root
    83011 83012 83013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum594 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum594 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum594 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum595 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum595 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum595 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum596 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum596 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum596 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147534) =
      [(83011, 2), (83012, 2), (83013, 2)])

/-- Fully split scalar CSR row 147535, above 1062871. -/
theorem row_147535 : ordinaryPi (FullData.A.row (147535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1062871) := ⟨Elkies28.K28Z035.datum599.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147535 : Fin 149155) 1062871
    Elkies28.K28Z035.datum599.translatedRoot Elkies28.K28Z035.datum600.translatedRoot Elkies28.K28Z035.datum601.translatedRoot
    Elkies28.K28Z035.datum599.exponent Elkies28.K28Z035.datum600.exponent Elkies28.K28Z035.datum601.exponent
    Elkies28.K28Z035.datum599.root Elkies28.K28Z035.datum600.root Elkies28.K28Z035.datum601.root
    83016 83017 83018
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum599 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum599 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum599 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum600 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum600 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum600 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum601 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum601 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum601 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83018, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147535) =
      [(83016, 2), (83017, 2), (83018, 2)])

/-- Fully split scalar CSR row 147536, above 1063033. -/
theorem row_147536 : ordinaryPi (FullData.A.row (147536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063033) := ⟨Elkies28.K28Z035.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147536 : Fin 149155) 1063033
    Elkies28.K28Z035.datum610.translatedRoot Elkies28.K28Z035.datum611.translatedRoot Elkies28.K28Z035.datum612.translatedRoot
    Elkies28.K28Z035.datum610.exponent Elkies28.K28Z035.datum611.exponent Elkies28.K28Z035.datum612.exponent
    Elkies28.K28Z035.datum610.root Elkies28.K28Z035.datum611.root Elkies28.K28Z035.datum612.root
    83027 83028 83029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum610 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum610 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum610 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum611 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum611 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum611 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum612 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum612 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum612 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147536) =
      [(83027, 2), (83028, 2), (83029, 2)])

/-- Fully split scalar CSR row 147537, above 1063157. -/
theorem row_147537 : ordinaryPi (FullData.A.row (147537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063157) := ⟨Elkies28.K28Z035.datum618.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147537 : Fin 149155) 1063157
    Elkies28.K28Z035.datum618.translatedRoot Elkies28.K28Z035.datum619.translatedRoot Elkies28.K28Z035.datum620.translatedRoot
    Elkies28.K28Z035.datum618.exponent Elkies28.K28Z035.datum619.exponent Elkies28.K28Z035.datum620.exponent
    Elkies28.K28Z035.datum618.root Elkies28.K28Z035.datum619.root Elkies28.K28Z035.datum620.root
    83035 83036 83037
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum618 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum618 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum618 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum619 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum619 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum619 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum620 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum620 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum620 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83037, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147537) =
      [(83035, 2), (83036, 2), (83037, 2)])

/-- Fully split scalar CSR row 147538, above 1063219. -/
theorem row_147538 : ordinaryPi (FullData.A.row (147538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063219) := ⟨Elkies28.K28Z035.datum624.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147538 : Fin 149155) 1063219
    Elkies28.K28Z035.datum624.translatedRoot Elkies28.K28Z035.datum625.translatedRoot Elkies28.K28Z035.datum626.translatedRoot
    Elkies28.K28Z035.datum624.exponent Elkies28.K28Z035.datum625.exponent Elkies28.K28Z035.datum626.exponent
    Elkies28.K28Z035.datum624.root Elkies28.K28Z035.datum625.root Elkies28.K28Z035.datum626.root
    83041 83042 83043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum624 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum624 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum624 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum625 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum625 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum625 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum626 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum626 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum626 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147538) =
      [(83041, 2), (83042, 2), (83043, 2)])

/-- Fully split scalar CSR row 147539, above 1063409. -/
theorem row_147539 : ordinaryPi (FullData.A.row (147539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063409) := ⟨Elkies28.K28Z035.datum630.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147539 : Fin 149155) 1063409
    Elkies28.K28Z035.datum630.translatedRoot Elkies28.K28Z035.datum631.translatedRoot Elkies28.K28Z035.datum632.translatedRoot
    Elkies28.K28Z035.datum630.exponent Elkies28.K28Z035.datum631.exponent Elkies28.K28Z035.datum632.exponent
    Elkies28.K28Z035.datum630.root Elkies28.K28Z035.datum631.root Elkies28.K28Z035.datum632.root
    83047 83048 83049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum630 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum630 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum630 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum631 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum631 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum631 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum632 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum632 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum632 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147539) =
      [(83047, 2), (83048, 2), (83049, 2)])

/-- Fully split scalar CSR row 147540, above 1063523. -/
theorem row_147540 : ordinaryPi (FullData.A.row (147540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063523) := ⟨Elkies28.K28Z035.datum637.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147540 : Fin 149155) 1063523
    Elkies28.K28Z035.datum637.translatedRoot Elkies28.K28Z035.datum638.translatedRoot Elkies28.K28Z035.datum639.translatedRoot
    Elkies28.K28Z035.datum637.exponent Elkies28.K28Z035.datum638.exponent Elkies28.K28Z035.datum639.exponent
    Elkies28.K28Z035.datum637.root Elkies28.K28Z035.datum638.root Elkies28.K28Z035.datum639.root
    83054 83055 83056
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum637 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum637 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum637 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum638 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum638 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum638 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum639 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum639 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum639 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83056, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147540) =
      [(83054, 2), (83055, 2), (83056, 2)])

/-- Fully split scalar CSR row 147541, above 1063553. -/
theorem row_147541 : ordinaryPi (FullData.A.row (147541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063553) := ⟨Elkies28.K28Z035.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147541 : Fin 149155) 1063553
    Elkies28.K28Z035.datum642.translatedRoot Elkies28.K28Z035.datum643.translatedRoot Elkies28.K28Z035.datum644.translatedRoot
    Elkies28.K28Z035.datum642.exponent Elkies28.K28Z035.datum643.exponent Elkies28.K28Z035.datum644.exponent
    Elkies28.K28Z035.datum642.root Elkies28.K28Z035.datum643.root Elkies28.K28Z035.datum644.root
    83059 83060 83061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum642 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum642 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum642 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum643 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum643 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum643 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum644 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum644 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum644 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147541) =
      [(83059, 2), (83060, 2), (83061, 2)])

/-- Fully split scalar CSR row 147542, above 1063729. -/
theorem row_147542 : ordinaryPi (FullData.A.row (147542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063729) := ⟨Elkies28.K28Z035.datum651.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147542 : Fin 149155) 1063729
    Elkies28.K28Z035.datum651.translatedRoot Elkies28.K28Z035.datum652.translatedRoot Elkies28.K28Z035.datum653.translatedRoot
    Elkies28.K28Z035.datum651.exponent Elkies28.K28Z035.datum652.exponent Elkies28.K28Z035.datum653.exponent
    Elkies28.K28Z035.datum651.root Elkies28.K28Z035.datum652.root Elkies28.K28Z035.datum653.root
    83068 83069 83070
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum651 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum651 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum651 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum652 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum652 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum652 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum653 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum653 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum653 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83070, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147542) =
      [(83068, 2), (83069, 2), (83070, 2)])

/-- Fully split scalar CSR row 147543, above 1063747. -/
theorem row_147543 : ordinaryPi (FullData.A.row (147543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063747) := ⟨Elkies28.K28Z035.datum655.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147543 : Fin 149155) 1063747
    Elkies28.K28Z035.datum655.translatedRoot Elkies28.K28Z035.datum656.translatedRoot Elkies28.K28Z035.datum657.translatedRoot
    Elkies28.K28Z035.datum655.exponent Elkies28.K28Z035.datum656.exponent Elkies28.K28Z035.datum657.exponent
    Elkies28.K28Z035.datum655.root Elkies28.K28Z035.datum656.root Elkies28.K28Z035.datum657.root
    83072 83073 83074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum655 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum655 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum655 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum656 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum656 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum656 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum657 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum657 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum657 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147543) =
      [(83072, 2), (83073, 2), (83074, 2)])

/-- Fully split scalar CSR row 147544, above 1063813. -/
theorem row_147544 : ordinaryPi (FullData.A.row (147544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063813) := ⟨Elkies28.K28Z035.datum660.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147544 : Fin 149155) 1063813
    Elkies28.K28Z035.datum660.translatedRoot Elkies28.K28Z035.datum661.translatedRoot Elkies28.K28Z035.datum662.translatedRoot
    Elkies28.K28Z035.datum660.exponent Elkies28.K28Z035.datum661.exponent Elkies28.K28Z035.datum662.exponent
    Elkies28.K28Z035.datum660.root Elkies28.K28Z035.datum661.root Elkies28.K28Z035.datum662.root
    83077 83078 83079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum660 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum660 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum660 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum661 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum661 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum661 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum662 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum662 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum662 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147544) =
      [(83077, 2), (83078, 2), (83079, 2)])

/-- Fully split scalar CSR row 147545, above 1063831. -/
theorem row_147545 : ordinaryPi (FullData.A.row (147545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1063831) := ⟨Elkies28.K28Z035.datum664.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147545 : Fin 149155) 1063831
    Elkies28.K28Z035.datum664.translatedRoot Elkies28.K28Z035.datum665.translatedRoot Elkies28.K28Z035.datum666.translatedRoot
    Elkies28.K28Z035.datum664.exponent Elkies28.K28Z035.datum665.exponent Elkies28.K28Z035.datum666.exponent
    Elkies28.K28Z035.datum664.root Elkies28.K28Z035.datum665.root Elkies28.K28Z035.datum666.root
    83081 83082 83083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum664 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum664 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum664 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum665 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum665 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum665 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum666 ∈ Elkies28.K28C415.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum666 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum666 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨83083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147545) =
      [(83081, 2), (83082, 2), (83083, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
