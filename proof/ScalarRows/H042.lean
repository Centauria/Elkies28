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
/-- Fully split scalar CSR row 137846, above 288403. -/
theorem row_137846 : ordinaryPi (FullData.A.row (137846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288403) := ⟨Elkies28.K28Q019.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137846 : Fin 149155) 288403
    Elkies28.K28Q019.datum099.translatedRoot Elkies28.K28Q019.datum100.translatedRoot Elkies28.K28Q019.datum101.translatedRoot
    Elkies28.K28Q019.datum099.exponent Elkies28.K28Q019.datum100.exponent Elkies28.K28Q019.datum101.exponent
    Elkies28.K28Q019.datum099.root Elkies28.K28Q019.datum100.root Elkies28.K28Q019.datum101.root
    25116 25117 25118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum099 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum099 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum100 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum100 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum101 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum101 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137846) =
      [(25116, 2), (25117, 2), (25118, 2)])

/-- Fully split scalar CSR row 137847, above 288493. -/
theorem row_137847 : ordinaryPi (FullData.A.row (137847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288493) := ⟨Elkies28.K28Q019.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137847 : Fin 149155) 288493
    Elkies28.K28Q019.datum107.translatedRoot Elkies28.K28Q019.datum108.translatedRoot Elkies28.K28Q019.datum109.translatedRoot
    Elkies28.K28Q019.datum107.exponent Elkies28.K28Q019.datum108.exponent Elkies28.K28Q019.datum109.exponent
    Elkies28.K28Q019.datum107.root Elkies28.K28Q019.datum108.root Elkies28.K28Q019.datum109.root
    25124 25125 25126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum107 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum107 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum108 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum108 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum109 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum109 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137847) =
      [(25124, 2), (25125, 2), (25126, 2)])

/-- Fully split scalar CSR row 137848, above 288527. -/
theorem row_137848 : ordinaryPi (FullData.A.row (137848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288527) := ⟨Elkies28.K28Q019.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137848 : Fin 149155) 288527
    Elkies28.K28Q019.datum111.translatedRoot Elkies28.K28Q019.datum112.translatedRoot Elkies28.K28Q019.datum113.translatedRoot
    Elkies28.K28Q019.datum111.exponent Elkies28.K28Q019.datum112.exponent Elkies28.K28Q019.datum113.exponent
    Elkies28.K28Q019.datum111.root Elkies28.K28Q019.datum112.root Elkies28.K28Q019.datum113.root
    25128 25129 25130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum111 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum111 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum112 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum112 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum113 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum113 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137848) =
      [(25128, 2), (25129, 2), (25130, 2)])

/-- Fully split scalar CSR row 137849, above 288731. -/
theorem row_137849 : ordinaryPi (FullData.A.row (137849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288731) := ⟨Elkies28.K28Q019.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137849 : Fin 149155) 288731
    Elkies28.K28Q019.datum125.translatedRoot Elkies28.K28Q019.datum126.translatedRoot Elkies28.K28Q019.datum127.translatedRoot
    Elkies28.K28Q019.datum125.exponent Elkies28.K28Q019.datum126.exponent Elkies28.K28Q019.datum127.exponent
    Elkies28.K28Q019.datum125.root Elkies28.K28Q019.datum126.root Elkies28.K28Q019.datum127.root
    25142 25143 25144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum125 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum125 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum126 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum126 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum127 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum127 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum127 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137849) =
      [(25142, 2), (25143, 2), (25144, 2)])

/-- Fully split scalar CSR row 137850, above 288833. -/
theorem row_137850 : ordinaryPi (FullData.A.row (137850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288833) := ⟨Elkies28.K28Q019.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137850 : Fin 149155) 288833
    Elkies28.K28Q019.datum132.translatedRoot Elkies28.K28Q019.datum133.translatedRoot Elkies28.K28Q019.datum134.translatedRoot
    Elkies28.K28Q019.datum132.exponent Elkies28.K28Q019.datum133.exponent Elkies28.K28Q019.datum134.exponent
    Elkies28.K28Q019.datum132.root Elkies28.K28Q019.datum133.root Elkies28.K28Q019.datum134.root
    25149 25150 25151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum132 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum132 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum133 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum133 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum134 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum134 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137850) =
      [(25149, 2), (25150, 2), (25151, 2)])

/-- Fully split scalar CSR row 137851, above 288839. -/
theorem row_137851 : ordinaryPi (FullData.A.row (137851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288839) := ⟨Elkies28.K28Q019.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137851 : Fin 149155) 288839
    Elkies28.K28Q019.datum135.translatedRoot Elkies28.K28Q019.datum136.translatedRoot Elkies28.K28Q019.datum137.translatedRoot
    Elkies28.K28Q019.datum135.exponent Elkies28.K28Q019.datum136.exponent Elkies28.K28Q019.datum137.exponent
    Elkies28.K28Q019.datum135.root Elkies28.K28Q019.datum136.root Elkies28.K28Q019.datum137.root
    25152 25153 25154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum135 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum135 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum136 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum136 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum137 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum137 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137851) =
      [(25152, 2), (25153, 2), (25154, 2)])

/-- Fully split scalar CSR row 137852, above 288929. -/
theorem row_137852 : ordinaryPi (FullData.A.row (137852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288929) := ⟨Elkies28.K28Q019.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137852 : Fin 149155) 288929
    Elkies28.K28Q019.datum142.translatedRoot Elkies28.K28Q019.datum143.translatedRoot Elkies28.K28Q019.datum144.translatedRoot
    Elkies28.K28Q019.datum142.exponent Elkies28.K28Q019.datum143.exponent Elkies28.K28Q019.datum144.exponent
    Elkies28.K28Q019.datum142.root Elkies28.K28Q019.datum143.root Elkies28.K28Q019.datum144.root
    25159 25160 25161
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum142 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum142 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum143 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum143 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum144 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum144 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25161, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137852) =
      [(25159, 2), (25160, 2), (25161, 2)])

/-- Fully split scalar CSR row 137853, above 289099. -/
theorem row_137853 : ordinaryPi (FullData.A.row (137853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 289099) := ⟨Elkies28.K28Q019.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137853 : Fin 149155) 289099
    Elkies28.K28Q019.datum157.translatedRoot Elkies28.K28Q019.datum158.translatedRoot Elkies28.K28Q019.datum159.translatedRoot
    Elkies28.K28Q019.datum157.exponent Elkies28.K28Q019.datum158.exponent Elkies28.K28Q019.datum159.exponent
    Elkies28.K28Q019.datum157.root Elkies28.K28Q019.datum158.root Elkies28.K28Q019.datum159.root
    25174 25175 25176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum157 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum157 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum158 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum158 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum159 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum159 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137853) =
      [(25174, 2), (25175, 2), (25176, 2)])

/-- Fully split scalar CSR row 137854, above 289241. -/
theorem row_137854 : ordinaryPi (FullData.A.row (137854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 289241) := ⟨Elkies28.K28Q019.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137854 : Fin 149155) 289241
    Elkies28.K28Q019.datum168.translatedRoot Elkies28.K28Q019.datum169.translatedRoot Elkies28.K28Q019.datum170.translatedRoot
    Elkies28.K28Q019.datum168.exponent Elkies28.K28Q019.datum169.exponent Elkies28.K28Q019.datum170.exponent
    Elkies28.K28Q019.datum168.root Elkies28.K28Q019.datum169.root Elkies28.K28Q019.datum170.root
    25185 25186 25187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum168 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum168 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum169 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum169 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum170 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum170 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137854) =
      [(25185, 2), (25186, 2), (25187, 2)])

/-- Fully split scalar CSR row 137855, above 289477. -/
theorem row_137855 : ordinaryPi (FullData.A.row (137855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 289477) := ⟨Elkies28.K28Q019.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137855 : Fin 149155) 289477
    Elkies28.K28Q019.datum184.translatedRoot Elkies28.K28Q019.datum185.translatedRoot Elkies28.K28Q019.datum186.translatedRoot
    Elkies28.K28Q019.datum184.exponent Elkies28.K28Q019.datum185.exponent Elkies28.K28Q019.datum186.exponent
    Elkies28.K28Q019.datum184.root Elkies28.K28Q019.datum185.root Elkies28.K28Q019.datum186.root
    25201 25202 25203
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum184 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum184 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum185 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum185 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum186 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum186 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25203, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137855) =
      [(25201, 2), (25202, 2), (25203, 2)])

/-- Fully split scalar CSR row 137856, above 289603. -/
theorem row_137856 : ordinaryPi (FullData.A.row (137856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 289603) := ⟨Elkies28.K28Q019.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137856 : Fin 149155) 289603
    Elkies28.K28Q019.datum191.translatedRoot Elkies28.K28Q019.datum192.translatedRoot Elkies28.K28Q019.datum193.translatedRoot
    Elkies28.K28Q019.datum191.exponent Elkies28.K28Q019.datum192.exponent Elkies28.K28Q019.datum193.exponent
    Elkies28.K28Q019.datum191.root Elkies28.K28Q019.datum192.root Elkies28.K28Q019.datum193.root
    25208 25209 25210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum191 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum191 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum192 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum192 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum193 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum193 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137856) =
      [(25208, 2), (25209, 2), (25210, 2)])

/-- Fully split scalar CSR row 137857, above 289643. -/
theorem row_137857 : ordinaryPi (FullData.A.row (137857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 289643) := ⟨Elkies28.K28Q019.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137857 : Fin 149155) 289643
    Elkies28.K28Q019.datum196.translatedRoot Elkies28.K28Q019.datum197.translatedRoot Elkies28.K28Q019.datum198.translatedRoot
    Elkies28.K28Q019.datum196.exponent Elkies28.K28Q019.datum197.exponent Elkies28.K28Q019.datum198.exponent
    Elkies28.K28Q019.datum196.root Elkies28.K28Q019.datum197.root Elkies28.K28Q019.datum198.root
    25213 25214 25215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum196 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum196 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum196 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum197 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum197 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum198 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum198 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137857) =
      [(25213, 2), (25214, 2), (25215, 2)])

/-- Fully split scalar CSR row 137858, above 289717. -/
theorem row_137858 : ordinaryPi (FullData.A.row (137858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 289717) := ⟨Elkies28.K28Q019.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137858 : Fin 149155) 289717
    Elkies28.K28Q019.datum201.translatedRoot Elkies28.K28Q019.datum202.translatedRoot Elkies28.K28Q019.datum203.translatedRoot
    Elkies28.K28Q019.datum201.exponent Elkies28.K28Q019.datum202.exponent Elkies28.K28Q019.datum203.exponent
    Elkies28.K28Q019.datum201.root Elkies28.K28Q019.datum202.root Elkies28.K28Q019.datum203.root
    25218 25219 25220
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum201 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum201 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum201 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum202 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum202 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum203 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum203 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25220, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137858) =
      [(25218, 2), (25219, 2), (25220, 2)])

/-- Fully split scalar CSR row 137859, above 289789. -/
theorem row_137859 : ordinaryPi (FullData.A.row (137859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 289789) := ⟨Elkies28.K28Q019.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137859 : Fin 149155) 289789
    Elkies28.K28Q019.datum209.translatedRoot Elkies28.K28Q019.datum210.translatedRoot Elkies28.K28Q019.datum211.translatedRoot
    Elkies28.K28Q019.datum209.exponent Elkies28.K28Q019.datum210.exponent Elkies28.K28Q019.datum211.exponent
    Elkies28.K28Q019.datum209.root Elkies28.K28Q019.datum210.root Elkies28.K28Q019.datum211.root
    25226 25227 25228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum209 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum209 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum209 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum210 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum210 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum210 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum211 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum211 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum211 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137859) =
      [(25226, 2), (25227, 2), (25228, 2)])

/-- Fully split scalar CSR row 137860, above 289889. -/
theorem row_137860 : ordinaryPi (FullData.A.row (137860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 289889) := ⟨Elkies28.K28Q019.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137860 : Fin 149155) 289889
    Elkies28.K28Q019.datum215.translatedRoot Elkies28.K28Q019.datum216.translatedRoot Elkies28.K28Q019.datum217.translatedRoot
    Elkies28.K28Q019.datum215.exponent Elkies28.K28Q019.datum216.exponent Elkies28.K28Q019.datum217.exponent
    Elkies28.K28Q019.datum215.root Elkies28.K28Q019.datum216.root Elkies28.K28Q019.datum217.root
    25232 25233 25234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum215 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum215 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum216 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum216 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum216 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum217 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum217 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum217 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137860) =
      [(25232, 2), (25233, 2), (25234, 2)])

/-- Fully split scalar CSR row 137861, above 289937. -/
theorem row_137861 : ordinaryPi (FullData.A.row (137861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 289937) := ⟨Elkies28.K28Q019.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137861 : Fin 149155) 289937
    Elkies28.K28Q019.datum219.translatedRoot Elkies28.K28Q019.datum220.translatedRoot Elkies28.K28Q019.datum221.translatedRoot
    Elkies28.K28Q019.datum219.exponent Elkies28.K28Q019.datum220.exponent Elkies28.K28Q019.datum221.exponent
    Elkies28.K28Q019.datum219.root Elkies28.K28Q019.datum220.root Elkies28.K28Q019.datum221.root
    25236 25237 25238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum219 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum219 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum220 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum220 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum220 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum221 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum221 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum221 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137861) =
      [(25236, 2), (25237, 2), (25238, 2)])

/-- Fully split scalar CSR row 137862, above 289951. -/
theorem row_137862 : ordinaryPi (FullData.A.row (137862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 289951) := ⟨Elkies28.K28Q019.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137862 : Fin 149155) 289951
    Elkies28.K28Q019.datum222.translatedRoot Elkies28.K28Q019.datum223.translatedRoot Elkies28.K28Q019.datum224.translatedRoot
    Elkies28.K28Q019.datum222.exponent Elkies28.K28Q019.datum223.exponent Elkies28.K28Q019.datum224.exponent
    Elkies28.K28Q019.datum222.root Elkies28.K28Q019.datum223.root Elkies28.K28Q019.datum224.root
    25239 25240 25241
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum222 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum222 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum222 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum223 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum223 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum223 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum224 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum224 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25241, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137862) =
      [(25239, 2), (25240, 2), (25241, 2)])

/-- Fully split scalar CSR row 137863, above 290021. -/
theorem row_137863 : ordinaryPi (FullData.A.row (137863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290021) := ⟨Elkies28.K28Q019.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137863 : Fin 149155) 290021
    Elkies28.K28Q019.datum227.translatedRoot Elkies28.K28Q019.datum228.translatedRoot Elkies28.K28Q019.datum229.translatedRoot
    Elkies28.K28Q019.datum227.exponent Elkies28.K28Q019.datum228.exponent Elkies28.K28Q019.datum229.exponent
    Elkies28.K28Q019.datum227.root Elkies28.K28Q019.datum228.root Elkies28.K28Q019.datum229.root
    25244 25245 25246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum227 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum227 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum227 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum228 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum228 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum228 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum229 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum229 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum229 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137863) =
      [(25244, 2), (25245, 2), (25246, 2)])

/-- Fully split scalar CSR row 137864, above 290083. -/
theorem row_137864 : ordinaryPi (FullData.A.row (137864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290083) := ⟨Elkies28.K28Q019.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137864 : Fin 149155) 290083
    Elkies28.K28Q019.datum236.translatedRoot Elkies28.K28Q019.datum237.translatedRoot Elkies28.K28Q019.datum238.translatedRoot
    Elkies28.K28Q019.datum236.exponent Elkies28.K28Q019.datum237.exponent Elkies28.K28Q019.datum238.exponent
    Elkies28.K28Q019.datum236.root Elkies28.K28Q019.datum237.root Elkies28.K28Q019.datum238.root
    25253 25254 25255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum236 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum236 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum237 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum237 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum238 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum238 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum238 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137864) =
      [(25253, 2), (25254, 2), (25255, 2)])

/-- Fully split scalar CSR row 137865, above 290189. -/
theorem row_137865 : ordinaryPi (FullData.A.row (137865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290189) := ⟨Elkies28.K28Q019.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137865 : Fin 149155) 290189
    Elkies28.K28Q019.datum243.translatedRoot Elkies28.K28Q019.datum244.translatedRoot Elkies28.K28Q019.datum245.translatedRoot
    Elkies28.K28Q019.datum243.exponent Elkies28.K28Q019.datum244.exponent Elkies28.K28Q019.datum245.exponent
    Elkies28.K28Q019.datum243.root Elkies28.K28Q019.datum244.root Elkies28.K28Q019.datum245.root
    25260 25261 25262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum243 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum243 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum243 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum244 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum244 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum244 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum245 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum245 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum245 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137865) =
      [(25260, 2), (25261, 2), (25262, 2)])

/-- Fully split scalar CSR row 137866, above 290233. -/
theorem row_137866 : ordinaryPi (FullData.A.row (137866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290233) := ⟨Elkies28.K28Q019.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137866 : Fin 149155) 290233
    Elkies28.K28Q019.datum249.translatedRoot Elkies28.K28Q019.datum250.translatedRoot Elkies28.K28Q019.datum251.translatedRoot
    Elkies28.K28Q019.datum249.exponent Elkies28.K28Q019.datum250.exponent Elkies28.K28Q019.datum251.exponent
    Elkies28.K28Q019.datum249.root Elkies28.K28Q019.datum250.root Elkies28.K28Q019.datum251.root
    25266 25267 25268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum249 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum249 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum249 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum250 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum250 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum250 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum251 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum251 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137866) =
      [(25266, 2), (25267, 2), (25268, 2)])

/-- Fully split scalar CSR row 137867, above 290489. -/
theorem row_137867 : ordinaryPi (FullData.A.row (137867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290489) := ⟨Elkies28.K28Q019.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137867 : Fin 149155) 290489
    Elkies28.K28Q019.datum266.translatedRoot Elkies28.K28Q019.datum267.translatedRoot Elkies28.K28Q019.datum268.translatedRoot
    Elkies28.K28Q019.datum266.exponent Elkies28.K28Q019.datum267.exponent Elkies28.K28Q019.datum268.exponent
    Elkies28.K28Q019.datum266.root Elkies28.K28Q019.datum267.root Elkies28.K28Q019.datum268.root
    25283 25284 25285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum266 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum266 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum267 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum267 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum267 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum268 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum268 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum268 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137867) =
      [(25283, 2), (25284, 2), (25285, 2)])

/-- Fully split scalar CSR row 137868, above 290497. -/
theorem row_137868 : ordinaryPi (FullData.A.row (137868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290497) := ⟨Elkies28.K28Q019.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137868 : Fin 149155) 290497
    Elkies28.K28Q019.datum269.translatedRoot Elkies28.K28Q019.datum270.translatedRoot Elkies28.K28Q019.datum271.translatedRoot
    Elkies28.K28Q019.datum269.exponent Elkies28.K28Q019.datum270.exponent Elkies28.K28Q019.datum271.exponent
    Elkies28.K28Q019.datum269.root Elkies28.K28Q019.datum270.root Elkies28.K28Q019.datum271.root
    25286 25287 25288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum269 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum269 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum269 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum270 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum270 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum270 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum271 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum271 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum271 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137868) =
      [(25286, 2), (25287, 2), (25288, 2)])

/-- Fully split scalar CSR row 137869, above 290531. -/
theorem row_137869 : ordinaryPi (FullData.A.row (137869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290531) := ⟨Elkies28.K28Q019.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137869 : Fin 149155) 290531
    Elkies28.K28Q019.datum272.translatedRoot Elkies28.K28Q019.datum273.translatedRoot Elkies28.K28Q019.datum274.translatedRoot
    Elkies28.K28Q019.datum272.exponent Elkies28.K28Q019.datum273.exponent Elkies28.K28Q019.datum274.exponent
    Elkies28.K28Q019.datum272.root Elkies28.K28Q019.datum273.root Elkies28.K28Q019.datum274.root
    25289 25290 25291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum272 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum272 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum272 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum273 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum273 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum273 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum274 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum274 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum274 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137869) =
      [(25289, 2), (25290, 2), (25291, 2)])

/-- Fully split scalar CSR row 137870, above 290539. -/
theorem row_137870 : ordinaryPi (FullData.A.row (137870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290539) := ⟨Elkies28.K28Q019.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137870 : Fin 149155) 290539
    Elkies28.K28Q019.datum276.translatedRoot Elkies28.K28Q019.datum277.translatedRoot Elkies28.K28Q019.datum278.translatedRoot
    Elkies28.K28Q019.datum276.exponent Elkies28.K28Q019.datum277.exponent Elkies28.K28Q019.datum278.exponent
    Elkies28.K28Q019.datum276.root Elkies28.K28Q019.datum277.root Elkies28.K28Q019.datum278.root
    25293 25294 25295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum276 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum276 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum277 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum277 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum277 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum278 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum278 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum278 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137870) =
      [(25293, 2), (25294, 2), (25295, 2)])

/-- Fully split scalar CSR row 137871, above 290557. -/
theorem row_137871 : ordinaryPi (FullData.A.row (137871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290557) := ⟨Elkies28.K28Q019.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137871 : Fin 149155) 290557
    Elkies28.K28Q019.datum279.translatedRoot Elkies28.K28Q019.datum280.translatedRoot Elkies28.K28Q019.datum281.translatedRoot
    Elkies28.K28Q019.datum279.exponent Elkies28.K28Q019.datum280.exponent Elkies28.K28Q019.datum281.exponent
    Elkies28.K28Q019.datum279.root Elkies28.K28Q019.datum280.root Elkies28.K28Q019.datum281.root
    25296 25297 25298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum279 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum279 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum279 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum280 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum280 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum280 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum281 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum281 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum281 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137871) =
      [(25296, 2), (25297, 2), (25298, 2)])

/-- Fully split scalar CSR row 137872, above 290597. -/
theorem row_137872 : ordinaryPi (FullData.A.row (137872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290597) := ⟨Elkies28.K28Q019.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137872 : Fin 149155) 290597
    Elkies28.K28Q019.datum283.translatedRoot Elkies28.K28Q019.datum284.translatedRoot Elkies28.K28Q019.datum285.translatedRoot
    Elkies28.K28Q019.datum283.exponent Elkies28.K28Q019.datum284.exponent Elkies28.K28Q019.datum285.exponent
    Elkies28.K28Q019.datum283.root Elkies28.K28Q019.datum284.root Elkies28.K28Q019.datum285.root
    25300 25301 25302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum283 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum283 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum283 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum284 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum284 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum284 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum285 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum285 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum285 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137872) =
      [(25300, 2), (25301, 2), (25302, 2)])

/-- Fully split scalar CSR row 137873, above 290617. -/
theorem row_137873 : ordinaryPi (FullData.A.row (137873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290617) := ⟨Elkies28.K28Q019.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137873 : Fin 149155) 290617
    Elkies28.K28Q019.datum287.translatedRoot Elkies28.K28Q019.datum288.translatedRoot Elkies28.K28Q019.datum289.translatedRoot
    Elkies28.K28Q019.datum287.exponent Elkies28.K28Q019.datum288.exponent Elkies28.K28Q019.datum289.exponent
    Elkies28.K28Q019.datum287.root Elkies28.K28Q019.datum288.root Elkies28.K28Q019.datum289.root
    25304 25305 25306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum287 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum287 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum287 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum288 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum288 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum288 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum289 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum289 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137873) =
      [(25304, 2), (25305, 2), (25306, 2)])

/-- Fully split scalar CSR row 137874, above 290669. -/
theorem row_137874 : ordinaryPi (FullData.A.row (137874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290669) := ⟨Elkies28.K28Q019.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137874 : Fin 149155) 290669
    Elkies28.K28Q019.datum294.translatedRoot Elkies28.K28Q019.datum295.translatedRoot Elkies28.K28Q019.datum296.translatedRoot
    Elkies28.K28Q019.datum294.exponent Elkies28.K28Q019.datum295.exponent Elkies28.K28Q019.datum296.exponent
    Elkies28.K28Q019.datum294.root Elkies28.K28Q019.datum295.root Elkies28.K28Q019.datum296.root
    25311 25312 25313
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum294 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum294 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum294 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum295 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum295 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum295 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum296 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum296 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum296 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25313, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137874) =
      [(25311, 2), (25312, 2), (25313, 2)])

/-- Fully split scalar CSR row 137875, above 290791. -/
theorem row_137875 : ordinaryPi (FullData.A.row (137875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290791) := ⟨Elkies28.K28Q019.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137875 : Fin 149155) 290791
    Elkies28.K28Q019.datum300.translatedRoot Elkies28.K28Q019.datum301.translatedRoot Elkies28.K28Q019.datum302.translatedRoot
    Elkies28.K28Q019.datum300.exponent Elkies28.K28Q019.datum301.exponent Elkies28.K28Q019.datum302.exponent
    Elkies28.K28Q019.datum300.root Elkies28.K28Q019.datum301.root Elkies28.K28Q019.datum302.root
    25317 25318 25319
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum300 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum300 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum301 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum301 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum301 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum302 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum302 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25319, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137875) =
      [(25317, 2), (25318, 2), (25319, 2)])

/-- Fully split scalar CSR row 137876, above 290821. -/
theorem row_137876 : ordinaryPi (FullData.A.row (137876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290821) := ⟨Elkies28.K28Q019.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137876 : Fin 149155) 290821
    Elkies28.K28Q019.datum303.translatedRoot Elkies28.K28Q019.datum304.translatedRoot Elkies28.K28Q019.datum305.translatedRoot
    Elkies28.K28Q019.datum303.exponent Elkies28.K28Q019.datum304.exponent Elkies28.K28Q019.datum305.exponent
    Elkies28.K28Q019.datum303.root Elkies28.K28Q019.datum304.root Elkies28.K28Q019.datum305.root
    25320 25321 25322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum303 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum303 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum303 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum304 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum304 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum304 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum305 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum305 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137876) =
      [(25320, 2), (25321, 2), (25322, 2)])

/-- Fully split scalar CSR row 137877, above 290879. -/
theorem row_137877 : ordinaryPi (FullData.A.row (137877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 290879) := ⟨Elkies28.K28Q019.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137877 : Fin 149155) 290879
    Elkies28.K28Q019.datum310.translatedRoot Elkies28.K28Q019.datum311.translatedRoot Elkies28.K28Q019.datum312.translatedRoot
    Elkies28.K28Q019.datum310.exponent Elkies28.K28Q019.datum311.exponent Elkies28.K28Q019.datum312.exponent
    Elkies28.K28Q019.datum310.root Elkies28.K28Q019.datum311.root Elkies28.K28Q019.datum312.root
    25327 25328 25329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum310 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum310 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum310 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum311 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum311 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum311 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum312 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum312 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum312 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137877) =
      [(25327, 2), (25328, 2), (25329, 2)])

/-- Fully split scalar CSR row 137878, above 291043. -/
theorem row_137878 : ordinaryPi (FullData.A.row (137878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291043) := ⟨Elkies28.K28Q019.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137878 : Fin 149155) 291043
    Elkies28.K28Q019.datum320.translatedRoot Elkies28.K28Q019.datum321.translatedRoot Elkies28.K28Q019.datum322.translatedRoot
    Elkies28.K28Q019.datum320.exponent Elkies28.K28Q019.datum321.exponent Elkies28.K28Q019.datum322.exponent
    Elkies28.K28Q019.datum320.root Elkies28.K28Q019.datum321.root Elkies28.K28Q019.datum322.root
    25337 25338 25339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum320 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum320 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum320 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum321 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum321 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum321 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum322 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum322 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum322 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137878) =
      [(25337, 2), (25338, 2), (25339, 2)])

/-- Fully split scalar CSR row 137879, above 291143. -/
theorem row_137879 : ordinaryPi (FullData.A.row (137879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291143) := ⟨Elkies28.K28Q019.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137879 : Fin 149155) 291143
    Elkies28.K28Q019.datum326.translatedRoot Elkies28.K28Q019.datum327.translatedRoot Elkies28.K28Q019.datum328.translatedRoot
    Elkies28.K28Q019.datum326.exponent Elkies28.K28Q019.datum327.exponent Elkies28.K28Q019.datum328.exponent
    Elkies28.K28Q019.datum326.root Elkies28.K28Q019.datum327.root Elkies28.K28Q019.datum328.root
    25343 25344 25345
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum326 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum326 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum326 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum327 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum327 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum327 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum328 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum328 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum328 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25345, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137879) =
      [(25343, 2), (25344, 2), (25345, 2)])

/-- Fully split scalar CSR row 137880, above 291299. -/
theorem row_137880 : ordinaryPi (FullData.A.row (137880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291299) := ⟨Elkies28.K28Q019.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137880 : Fin 149155) 291299
    Elkies28.K28Q019.datum337.translatedRoot Elkies28.K28Q019.datum338.translatedRoot Elkies28.K28Q019.datum339.translatedRoot
    Elkies28.K28Q019.datum337.exponent Elkies28.K28Q019.datum338.exponent Elkies28.K28Q019.datum339.exponent
    Elkies28.K28Q019.datum337.root Elkies28.K28Q019.datum338.root Elkies28.K28Q019.datum339.root
    25354 25355 25356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum337 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum337 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum337 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum338 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum338 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum338 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum339 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum339 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum339 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137880) =
      [(25354, 2), (25355, 2), (25356, 2)])

/-- Fully split scalar CSR row 137881, above 291367. -/
theorem row_137881 : ordinaryPi (FullData.A.row (137881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291367) := ⟨Elkies28.K28Q019.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137881 : Fin 149155) 291367
    Elkies28.K28Q019.datum343.translatedRoot Elkies28.K28Q019.datum344.translatedRoot Elkies28.K28Q019.datum345.translatedRoot
    Elkies28.K28Q019.datum343.exponent Elkies28.K28Q019.datum344.exponent Elkies28.K28Q019.datum345.exponent
    Elkies28.K28Q019.datum343.root Elkies28.K28Q019.datum344.root Elkies28.K28Q019.datum345.root
    25360 25361 25362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum343 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum343 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum343 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum344 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum344 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum345 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum345 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum345 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137881) =
      [(25360, 2), (25361, 2), (25362, 2)])

/-- Fully split scalar CSR row 137882, above 291373. -/
theorem row_137882 : ordinaryPi (FullData.A.row (137882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291373) := ⟨Elkies28.K28Q019.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137882 : Fin 149155) 291373
    Elkies28.K28Q019.datum347.translatedRoot Elkies28.K28Q019.datum348.translatedRoot Elkies28.K28Q019.datum349.translatedRoot
    Elkies28.K28Q019.datum347.exponent Elkies28.K28Q019.datum348.exponent Elkies28.K28Q019.datum349.exponent
    Elkies28.K28Q019.datum347.root Elkies28.K28Q019.datum348.root Elkies28.K28Q019.datum349.root
    25364 25365 25366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum347 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum347 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum347 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum348 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum348 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum348 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum349 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum349 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum349 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137882) =
      [(25364, 2), (25365, 2), (25366, 2)])

/-- Fully split scalar CSR row 137883, above 291491. -/
theorem row_137883 : ordinaryPi (FullData.A.row (137883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291491) := ⟨Elkies28.K28Q019.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137883 : Fin 149155) 291491
    Elkies28.K28Q019.datum353.translatedRoot Elkies28.K28Q019.datum354.translatedRoot Elkies28.K28Q019.datum355.translatedRoot
    Elkies28.K28Q019.datum353.exponent Elkies28.K28Q019.datum354.exponent Elkies28.K28Q019.datum355.exponent
    Elkies28.K28Q019.datum353.root Elkies28.K28Q019.datum354.root Elkies28.K28Q019.datum355.root
    25370 25371 25372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum353 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum353 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum353 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum354 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum354 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum354 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum355 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum355 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum355 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137883) =
      [(25370, 2), (25371, 2), (25372, 2)])

/-- Fully split scalar CSR row 137884, above 291649. -/
theorem row_137884 : ordinaryPi (FullData.A.row (137884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291649) := ⟨Elkies28.K28Q019.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137884 : Fin 149155) 291649
    Elkies28.K28Q019.datum362.translatedRoot Elkies28.K28Q019.datum363.translatedRoot Elkies28.K28Q019.datum364.translatedRoot
    Elkies28.K28Q019.datum362.exponent Elkies28.K28Q019.datum363.exponent Elkies28.K28Q019.datum364.exponent
    Elkies28.K28Q019.datum362.root Elkies28.K28Q019.datum363.root Elkies28.K28Q019.datum364.root
    25379 25380 25381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum362 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum362 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum362 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum363 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum363 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum363 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum364 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum364 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum364 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137884) =
      [(25379, 2), (25380, 2), (25381, 2)])

/-- Fully split scalar CSR row 137885, above 291701. -/
theorem row_137885 : ordinaryPi (FullData.A.row (137885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291701) := ⟨Elkies28.K28Q019.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137885 : Fin 149155) 291701
    Elkies28.K28Q019.datum368.translatedRoot Elkies28.K28Q019.datum369.translatedRoot Elkies28.K28Q019.datum370.translatedRoot
    Elkies28.K28Q019.datum368.exponent Elkies28.K28Q019.datum369.exponent Elkies28.K28Q019.datum370.exponent
    Elkies28.K28Q019.datum368.root Elkies28.K28Q019.datum369.root Elkies28.K28Q019.datum370.root
    25385 25386 25387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum368 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum368 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum368 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum369 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum369 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum369 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum370 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum370 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum370 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137885) =
      [(25385, 2), (25386, 2), (25387, 2)])

/-- Fully split scalar CSR row 137886, above 291751. -/
theorem row_137886 : ordinaryPi (FullData.A.row (137886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291751) := ⟨Elkies28.K28Q019.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137886 : Fin 149155) 291751
    Elkies28.K28Q019.datum373.translatedRoot Elkies28.K28Q019.datum374.translatedRoot Elkies28.K28Q019.datum375.translatedRoot
    Elkies28.K28Q019.datum373.exponent Elkies28.K28Q019.datum374.exponent Elkies28.K28Q019.datum375.exponent
    Elkies28.K28Q019.datum373.root Elkies28.K28Q019.datum374.root Elkies28.K28Q019.datum375.root
    25390 25391 25392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum373 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum373 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum373 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum374 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum374 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum374 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum375 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum375 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum375 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137886) =
      [(25390, 2), (25391, 2), (25392, 2)])

/-- Fully split scalar CSR row 137887, above 291833. -/
theorem row_137887 : ordinaryPi (FullData.A.row (137887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291833) := ⟨Elkies28.K28Q019.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137887 : Fin 149155) 291833
    Elkies28.K28Q019.datum379.translatedRoot Elkies28.K28Q019.datum380.translatedRoot Elkies28.K28Q019.datum381.translatedRoot
    Elkies28.K28Q019.datum379.exponent Elkies28.K28Q019.datum380.exponent Elkies28.K28Q019.datum381.exponent
    Elkies28.K28Q019.datum379.root Elkies28.K28Q019.datum380.root Elkies28.K28Q019.datum381.root
    25396 25397 25398
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum379 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum379 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum379 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum380 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum380 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum380 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum381 ∈ Elkies28.K28C126.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum381 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum381 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25398, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137887) =
      [(25396, 2), (25397, 2), (25398, 2)])

/-- Fully split scalar CSR row 137888, above 291857. -/
theorem row_137888 : ordinaryPi (FullData.A.row (137888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291857) := ⟨Elkies28.K28Q019.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137888 : Fin 149155) 291857
    Elkies28.K28Q019.datum383.translatedRoot Elkies28.K28Q019.datum384.translatedRoot Elkies28.K28Q019.datum385.translatedRoot
    Elkies28.K28Q019.datum383.exponent Elkies28.K28Q019.datum384.exponent Elkies28.K28Q019.datum385.exponent
    Elkies28.K28Q019.datum383.root Elkies28.K28Q019.datum384.root Elkies28.K28Q019.datum385.root
    25400 25401 25402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum383 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum383 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum383 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum384 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum384 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum384 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum385 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum385 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum385 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137888) =
      [(25400, 2), (25401, 2), (25402, 2)])

/-- Fully split scalar CSR row 137889, above 291971. -/
theorem row_137889 : ordinaryPi (FullData.A.row (137889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291971) := ⟨Elkies28.K28Q019.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137889 : Fin 149155) 291971
    Elkies28.K28Q019.datum389.translatedRoot Elkies28.K28Q019.datum390.translatedRoot Elkies28.K28Q019.datum391.translatedRoot
    Elkies28.K28Q019.datum389.exponent Elkies28.K28Q019.datum390.exponent Elkies28.K28Q019.datum391.exponent
    Elkies28.K28Q019.datum389.root Elkies28.K28Q019.datum390.root Elkies28.K28Q019.datum391.root
    25406 25407 25408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum389 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum389 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum389 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum390 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum390 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum390 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum391 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum391 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum391 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137889) =
      [(25406, 2), (25407, 2), (25408, 2)])

/-- Fully split scalar CSR row 137890, above 291997. -/
theorem row_137890 : ordinaryPi (FullData.A.row (137890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 291997) := ⟨Elkies28.K28Q019.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137890 : Fin 149155) 291997
    Elkies28.K28Q019.datum393.translatedRoot Elkies28.K28Q019.datum394.translatedRoot Elkies28.K28Q019.datum395.translatedRoot
    Elkies28.K28Q019.datum393.exponent Elkies28.K28Q019.datum394.exponent Elkies28.K28Q019.datum395.exponent
    Elkies28.K28Q019.datum393.root Elkies28.K28Q019.datum394.root Elkies28.K28Q019.datum395.root
    25410 25411 25412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum393 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum393 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum393 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum394 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum394 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum394 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum395 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum395 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum395 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137890) =
      [(25410, 2), (25411, 2), (25412, 2)])

/-- Fully split scalar CSR row 137891, above 292027. -/
theorem row_137891 : ordinaryPi (FullData.A.row (137891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 292027) := ⟨Elkies28.K28Q019.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137891 : Fin 149155) 292027
    Elkies28.K28Q019.datum397.translatedRoot Elkies28.K28Q019.datum398.translatedRoot Elkies28.K28Q019.datum399.translatedRoot
    Elkies28.K28Q019.datum397.exponent Elkies28.K28Q019.datum398.exponent Elkies28.K28Q019.datum399.exponent
    Elkies28.K28Q019.datum397.root Elkies28.K28Q019.datum398.root Elkies28.K28Q019.datum399.root
    25414 25415 25416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum397 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum397 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum397 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum398 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum398 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum398 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum399 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum399 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum399 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137891) =
      [(25414, 2), (25415, 2), (25416, 2)])

/-- Fully split scalar CSR row 137892, above 292181. -/
theorem row_137892 : ordinaryPi (FullData.A.row (137892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 292181) := ⟨Elkies28.K28Q020.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137892 : Fin 149155) 292181
    Elkies28.K28Q020.datum007.translatedRoot Elkies28.K28Q020.datum008.translatedRoot Elkies28.K28Q020.datum009.translatedRoot
    Elkies28.K28Q020.datum007.exponent Elkies28.K28Q020.datum008.exponent Elkies28.K28Q020.datum009.exponent
    Elkies28.K28Q020.datum007.root Elkies28.K28Q020.datum008.root Elkies28.K28Q020.datum009.root
    25424 25425 25426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum007 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum007 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum008 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum008 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum009 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum009 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137892) =
      [(25424, 2), (25425, 2), (25426, 2)])

/-- Fully split scalar CSR row 137893, above 292667. -/
theorem row_137893 : ordinaryPi (FullData.A.row (137893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 292667) := ⟨Elkies28.K28Q020.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137893 : Fin 149155) 292667
    Elkies28.K28Q020.datum030.translatedRoot Elkies28.K28Q020.datum031.translatedRoot Elkies28.K28Q020.datum032.translatedRoot
    Elkies28.K28Q020.datum030.exponent Elkies28.K28Q020.datum031.exponent Elkies28.K28Q020.datum032.exponent
    Elkies28.K28Q020.datum030.root Elkies28.K28Q020.datum031.root Elkies28.K28Q020.datum032.root
    25447 25448 25449
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum030 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum030 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum031 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum031 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum032 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum032 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25449, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137893) =
      [(25447, 2), (25448, 2), (25449, 2)])

/-- Fully split scalar CSR row 137894, above 292703. -/
theorem row_137894 : ordinaryPi (FullData.A.row (137894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 292703) := ⟨Elkies28.K28Q020.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137894 : Fin 149155) 292703
    Elkies28.K28Q020.datum035.translatedRoot Elkies28.K28Q020.datum036.translatedRoot Elkies28.K28Q020.datum037.translatedRoot
    Elkies28.K28Q020.datum035.exponent Elkies28.K28Q020.datum036.exponent Elkies28.K28Q020.datum037.exponent
    Elkies28.K28Q020.datum035.root Elkies28.K28Q020.datum036.root Elkies28.K28Q020.datum037.root
    25452 25453 25454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum035 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum035 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum036 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum036 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum037 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum037 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137894) =
      [(25452, 2), (25453, 2), (25454, 2)])

/-- Fully split scalar CSR row 137895, above 292717. -/
theorem row_137895 : ordinaryPi (FullData.A.row (137895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 292717) := ⟨Elkies28.K28Q020.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137895 : Fin 149155) 292717
    Elkies28.K28Q020.datum038.translatedRoot Elkies28.K28Q020.datum039.translatedRoot Elkies28.K28Q020.datum040.translatedRoot
    Elkies28.K28Q020.datum038.exponent Elkies28.K28Q020.datum039.exponent Elkies28.K28Q020.datum040.exponent
    Elkies28.K28Q020.datum038.root Elkies28.K28Q020.datum039.root Elkies28.K28Q020.datum040.root
    25455 25456 25457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum038 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum038 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum038 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum039 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum039 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum040 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum040 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137895) =
      [(25455, 2), (25456, 2), (25457, 2)])

/-- Fully split scalar CSR row 137896, above 292801. -/
theorem row_137896 : ordinaryPi (FullData.A.row (137896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 292801) := ⟨Elkies28.K28Q020.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137896 : Fin 149155) 292801
    Elkies28.K28Q020.datum043.translatedRoot Elkies28.K28Q020.datum044.translatedRoot Elkies28.K28Q020.datum045.translatedRoot
    Elkies28.K28Q020.datum043.exponent Elkies28.K28Q020.datum044.exponent Elkies28.K28Q020.datum045.exponent
    Elkies28.K28Q020.datum043.root Elkies28.K28Q020.datum044.root Elkies28.K28Q020.datum045.root
    25460 25461 25462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum043 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum043 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum044 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum044 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum045 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum045 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137896) =
      [(25460, 2), (25461, 2), (25462, 2)])

/-- Fully split scalar CSR row 137897, above 292807. -/
theorem row_137897 : ordinaryPi (FullData.A.row (137897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 292807) := ⟨Elkies28.K28Q020.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137897 : Fin 149155) 292807
    Elkies28.K28Q020.datum046.translatedRoot Elkies28.K28Q020.datum047.translatedRoot Elkies28.K28Q020.datum048.translatedRoot
    Elkies28.K28Q020.datum046.exponent Elkies28.K28Q020.datum047.exponent Elkies28.K28Q020.datum048.exponent
    Elkies28.K28Q020.datum046.root Elkies28.K28Q020.datum047.root Elkies28.K28Q020.datum048.root
    25463 25464 25465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum046 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum046 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum047 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum047 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum048 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum048 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137897) =
      [(25463, 2), (25464, 2), (25465, 2)])

/-- Fully split scalar CSR row 137898, above 292969. -/
theorem row_137898 : ordinaryPi (FullData.A.row (137898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 292969) := ⟨Elkies28.K28Q020.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137898 : Fin 149155) 292969
    Elkies28.K28Q020.datum054.translatedRoot Elkies28.K28Q020.datum055.translatedRoot Elkies28.K28Q020.datum056.translatedRoot
    Elkies28.K28Q020.datum054.exponent Elkies28.K28Q020.datum055.exponent Elkies28.K28Q020.datum056.exponent
    Elkies28.K28Q020.datum054.root Elkies28.K28Q020.datum055.root Elkies28.K28Q020.datum056.root
    25471 25472 25473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum054 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum054 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum055 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum055 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum056 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum056 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137898) =
      [(25471, 2), (25472, 2), (25473, 2)])

/-- Fully split scalar CSR row 137899, above 293129. -/
theorem row_137899 : ordinaryPi (FullData.A.row (137899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 293129) := ⟨Elkies28.K28Q020.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137899 : Fin 149155) 293129
    Elkies28.K28Q020.datum067.translatedRoot Elkies28.K28Q020.datum068.translatedRoot Elkies28.K28Q020.datum069.translatedRoot
    Elkies28.K28Q020.datum067.exponent Elkies28.K28Q020.datum068.exponent Elkies28.K28Q020.datum069.exponent
    Elkies28.K28Q020.datum067.root Elkies28.K28Q020.datum068.root Elkies28.K28Q020.datum069.root
    25484 25485 25486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum067 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum067 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum068 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum068 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum069 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum069 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137899) =
      [(25484, 2), (25485, 2), (25486, 2)])

/-- Fully split scalar CSR row 137900, above 293147. -/
theorem row_137900 : ordinaryPi (FullData.A.row (137900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 293147) := ⟨Elkies28.K28Q020.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137900 : Fin 149155) 293147
    Elkies28.K28Q020.datum070.translatedRoot Elkies28.K28Q020.datum071.translatedRoot Elkies28.K28Q020.datum072.translatedRoot
    Elkies28.K28Q020.datum070.exponent Elkies28.K28Q020.datum071.exponent Elkies28.K28Q020.datum072.exponent
    Elkies28.K28Q020.datum070.root Elkies28.K28Q020.datum071.root Elkies28.K28Q020.datum072.root
    25487 25488 25489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum070 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum070 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum071 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum071 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum072 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum072 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137900) =
      [(25487, 2), (25488, 2), (25489, 2)])

/-- Fully split scalar CSR row 137901, above 293263. -/
theorem row_137901 : ordinaryPi (FullData.A.row (137901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 293263) := ⟨Elkies28.K28Q020.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137901 : Fin 149155) 293263
    Elkies28.K28Q020.datum082.translatedRoot Elkies28.K28Q020.datum083.translatedRoot Elkies28.K28Q020.datum084.translatedRoot
    Elkies28.K28Q020.datum082.exponent Elkies28.K28Q020.datum083.exponent Elkies28.K28Q020.datum084.exponent
    Elkies28.K28Q020.datum082.root Elkies28.K28Q020.datum083.root Elkies28.K28Q020.datum084.root
    25499 25500 25501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum082 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum082 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum083 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum083 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum084 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum084 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137901) =
      [(25499, 2), (25500, 2), (25501, 2)])

/-- Fully split scalar CSR row 137902, above 293357. -/
theorem row_137902 : ordinaryPi (FullData.A.row (137902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 293357) := ⟨Elkies28.K28Q020.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137902 : Fin 149155) 293357
    Elkies28.K28Q020.datum090.translatedRoot Elkies28.K28Q020.datum091.translatedRoot Elkies28.K28Q020.datum092.translatedRoot
    Elkies28.K28Q020.datum090.exponent Elkies28.K28Q020.datum091.exponent Elkies28.K28Q020.datum092.exponent
    Elkies28.K28Q020.datum090.root Elkies28.K28Q020.datum091.root Elkies28.K28Q020.datum092.root
    25507 25508 25509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum090 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum090 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum091 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum091 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum092 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum092 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137902) =
      [(25507, 2), (25508, 2), (25509, 2)])

/-- Fully split scalar CSR row 137903, above 293441. -/
theorem row_137903 : ordinaryPi (FullData.A.row (137903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 293441) := ⟨Elkies28.K28Q020.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137903 : Fin 149155) 293441
    Elkies28.K28Q020.datum096.translatedRoot Elkies28.K28Q020.datum097.translatedRoot Elkies28.K28Q020.datum098.translatedRoot
    Elkies28.K28Q020.datum096.exponent Elkies28.K28Q020.datum097.exponent Elkies28.K28Q020.datum098.exponent
    Elkies28.K28Q020.datum096.root Elkies28.K28Q020.datum097.root Elkies28.K28Q020.datum098.root
    25513 25514 25515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum096 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum096 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum097 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum097 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum098 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum098 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137903) =
      [(25513, 2), (25514, 2), (25515, 2)])

/-- Fully split scalar CSR row 137904, above 293677. -/
theorem row_137904 : ordinaryPi (FullData.A.row (137904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 293677) := ⟨Elkies28.K28Q020.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137904 : Fin 149155) 293677
    Elkies28.K28Q020.datum102.translatedRoot Elkies28.K28Q020.datum103.translatedRoot Elkies28.K28Q020.datum104.translatedRoot
    Elkies28.K28Q020.datum102.exponent Elkies28.K28Q020.datum103.exponent Elkies28.K28Q020.datum104.exponent
    Elkies28.K28Q020.datum102.root Elkies28.K28Q020.datum103.root Elkies28.K28Q020.datum104.root
    25519 25520 25521
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum102 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum102 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum103 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum103 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum104 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum104 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25521, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137904) =
      [(25519, 2), (25520, 2), (25521, 2)])

/-- Fully split scalar CSR row 137905, above 293681. -/
theorem row_137905 : ordinaryPi (FullData.A.row (137905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 293681) := ⟨Elkies28.K28Q020.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137905 : Fin 149155) 293681
    Elkies28.K28Q020.datum105.translatedRoot Elkies28.K28Q020.datum106.translatedRoot Elkies28.K28Q020.datum107.translatedRoot
    Elkies28.K28Q020.datum105.exponent Elkies28.K28Q020.datum106.exponent Elkies28.K28Q020.datum107.exponent
    Elkies28.K28Q020.datum105.root Elkies28.K28Q020.datum106.root Elkies28.K28Q020.datum107.root
    25522 25523 25524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum105 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum105 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum106 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum106 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum107 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum107 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137905) =
      [(25522, 2), (25523, 2), (25524, 2)])

/-- Fully split scalar CSR row 137906, above 293717. -/
theorem row_137906 : ordinaryPi (FullData.A.row (137906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 293717) := ⟨Elkies28.K28Q020.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137906 : Fin 149155) 293717
    Elkies28.K28Q020.datum109.translatedRoot Elkies28.K28Q020.datum110.translatedRoot Elkies28.K28Q020.datum111.translatedRoot
    Elkies28.K28Q020.datum109.exponent Elkies28.K28Q020.datum110.exponent Elkies28.K28Q020.datum111.exponent
    Elkies28.K28Q020.datum109.root Elkies28.K28Q020.datum110.root Elkies28.K28Q020.datum111.root
    25526 25527 25528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum109 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum109 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum110 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum110 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum111 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum111 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137906) =
      [(25526, 2), (25527, 2), (25528, 2)])

/-- Fully split scalar CSR row 137907, above 293863. -/
theorem row_137907 : ordinaryPi (FullData.A.row (137907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 293863) := ⟨Elkies28.K28Q020.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137907 : Fin 149155) 293863
    Elkies28.K28Q020.datum118.translatedRoot Elkies28.K28Q020.datum119.translatedRoot Elkies28.K28Q020.datum120.translatedRoot
    Elkies28.K28Q020.datum118.exponent Elkies28.K28Q020.datum119.exponent Elkies28.K28Q020.datum120.exponent
    Elkies28.K28Q020.datum118.root Elkies28.K28Q020.datum119.root Elkies28.K28Q020.datum120.root
    25535 25536 25537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum118 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum118 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum119 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum119 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum120 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum120 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum120 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137907) =
      [(25535, 2), (25536, 2), (25537, 2)])

/-- Fully split scalar CSR row 137908, above 294103. -/
theorem row_137908 : ordinaryPi (FullData.A.row (137908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294103) := ⟨Elkies28.K28Q020.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137908 : Fin 149155) 294103
    Elkies28.K28Q020.datum130.translatedRoot Elkies28.K28Q020.datum131.translatedRoot Elkies28.K28Q020.datum132.translatedRoot
    Elkies28.K28Q020.datum130.exponent Elkies28.K28Q020.datum131.exponent Elkies28.K28Q020.datum132.exponent
    Elkies28.K28Q020.datum130.root Elkies28.K28Q020.datum131.root Elkies28.K28Q020.datum132.root
    25547 25548 25549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum130 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum130 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum131 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum131 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum132 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum132 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137908) =
      [(25547, 2), (25548, 2), (25549, 2)])

/-- Fully split scalar CSR row 137909, above 294211. -/
theorem row_137909 : ordinaryPi (FullData.A.row (137909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294211) := ⟨Elkies28.K28Q020.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137909 : Fin 149155) 294211
    Elkies28.K28Q020.datum134.translatedRoot Elkies28.K28Q020.datum135.translatedRoot Elkies28.K28Q020.datum136.translatedRoot
    Elkies28.K28Q020.datum134.exponent Elkies28.K28Q020.datum135.exponent Elkies28.K28Q020.datum136.exponent
    Elkies28.K28Q020.datum134.root Elkies28.K28Q020.datum135.root Elkies28.K28Q020.datum136.root
    25551 25552 25553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum134 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum134 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum135 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum135 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum136 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum136 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137909) =
      [(25551, 2), (25552, 2), (25553, 2)])

/-- Fully split scalar CSR row 137910, above 294319. -/
theorem row_137910 : ordinaryPi (FullData.A.row (137910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294319) := ⟨Elkies28.K28Q020.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137910 : Fin 149155) 294319
    Elkies28.K28Q020.datum143.translatedRoot Elkies28.K28Q020.datum144.translatedRoot Elkies28.K28Q020.datum145.translatedRoot
    Elkies28.K28Q020.datum143.exponent Elkies28.K28Q020.datum144.exponent Elkies28.K28Q020.datum145.exponent
    Elkies28.K28Q020.datum143.root Elkies28.K28Q020.datum144.root Elkies28.K28Q020.datum145.root
    25560 25561 25562
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum143 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum143 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum144 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum144 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum145 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum145 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25562, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137910) =
      [(25560, 2), (25561, 2), (25562, 2)])

/-- Fully split scalar CSR row 137911, above 294383. -/
theorem row_137911 : ordinaryPi (FullData.A.row (137911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294383) := ⟨Elkies28.K28Q020.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137911 : Fin 149155) 294383
    Elkies28.K28Q020.datum150.translatedRoot Elkies28.K28Q020.datum151.translatedRoot Elkies28.K28Q020.datum152.translatedRoot
    Elkies28.K28Q020.datum150.exponent Elkies28.K28Q020.datum151.exponent Elkies28.K28Q020.datum152.exponent
    Elkies28.K28Q020.datum150.root Elkies28.K28Q020.datum151.root Elkies28.K28Q020.datum152.root
    25567 25568 25569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum150 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum150 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum151 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum151 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum152 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum152 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137911) =
      [(25567, 2), (25568, 2), (25569, 2)])

/-- Fully split scalar CSR row 137912, above 294509. -/
theorem row_137912 : ordinaryPi (FullData.A.row (137912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294509) := ⟨Elkies28.K28Q020.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137912 : Fin 149155) 294509
    Elkies28.K28Q020.datum156.translatedRoot Elkies28.K28Q020.datum157.translatedRoot Elkies28.K28Q020.datum158.translatedRoot
    Elkies28.K28Q020.datum156.exponent Elkies28.K28Q020.datum157.exponent Elkies28.K28Q020.datum158.exponent
    Elkies28.K28Q020.datum156.root Elkies28.K28Q020.datum157.root Elkies28.K28Q020.datum158.root
    25573 25574 25575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum156 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum156 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum157 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum157 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum158 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum158 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137912) =
      [(25573, 2), (25574, 2), (25575, 2)])

/-- Fully split scalar CSR row 137913, above 294529. -/
theorem row_137913 : ordinaryPi (FullData.A.row (137913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294529) := ⟨Elkies28.K28Q020.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137913 : Fin 149155) 294529
    Elkies28.K28Q020.datum160.translatedRoot Elkies28.K28Q020.datum161.translatedRoot Elkies28.K28Q020.datum162.translatedRoot
    Elkies28.K28Q020.datum160.exponent Elkies28.K28Q020.datum161.exponent Elkies28.K28Q020.datum162.exponent
    Elkies28.K28Q020.datum160.root Elkies28.K28Q020.datum161.root Elkies28.K28Q020.datum162.root
    25577 25578 25579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum160 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum160 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum161 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum161 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum162 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum162 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137913) =
      [(25577, 2), (25578, 2), (25579, 2)])

/-- Fully split scalar CSR row 137914, above 294761. -/
theorem row_137914 : ordinaryPi (FullData.A.row (137914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294761) := ⟨Elkies28.K28Q020.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137914 : Fin 149155) 294761
    Elkies28.K28Q020.datum169.translatedRoot Elkies28.K28Q020.datum170.translatedRoot Elkies28.K28Q020.datum171.translatedRoot
    Elkies28.K28Q020.datum169.exponent Elkies28.K28Q020.datum170.exponent Elkies28.K28Q020.datum171.exponent
    Elkies28.K28Q020.datum169.root Elkies28.K28Q020.datum170.root Elkies28.K28Q020.datum171.root
    25586 25587 25588
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum169 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum169 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum170 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum170 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum171 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum171 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25588, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137914) =
      [(25586, 2), (25587, 2), (25588, 2)])

/-- Fully split scalar CSR row 137915, above 294821. -/
theorem row_137915 : ordinaryPi (FullData.A.row (137915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294821) := ⟨Elkies28.K28Q020.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137915 : Fin 149155) 294821
    Elkies28.K28Q020.datum177.translatedRoot Elkies28.K28Q020.datum178.translatedRoot Elkies28.K28Q020.datum179.translatedRoot
    Elkies28.K28Q020.datum177.exponent Elkies28.K28Q020.datum178.exponent Elkies28.K28Q020.datum179.exponent
    Elkies28.K28Q020.datum177.root Elkies28.K28Q020.datum178.root Elkies28.K28Q020.datum179.root
    25594 25595 25596
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum177 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum177 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum177 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum178 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum178 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum178 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum179 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum179 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25596, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137915) =
      [(25594, 2), (25595, 2), (25596, 2)])

/-- Fully split scalar CSR row 137916, above 294887. -/
theorem row_137916 : ordinaryPi (FullData.A.row (137916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294887) := ⟨Elkies28.K28Q020.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137916 : Fin 149155) 294887
    Elkies28.K28Q020.datum181.translatedRoot Elkies28.K28Q020.datum182.translatedRoot Elkies28.K28Q020.datum183.translatedRoot
    Elkies28.K28Q020.datum181.exponent Elkies28.K28Q020.datum182.exponent Elkies28.K28Q020.datum183.exponent
    Elkies28.K28Q020.datum181.root Elkies28.K28Q020.datum182.root Elkies28.K28Q020.datum183.root
    25598 25599 25600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum181 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum181 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum182 ∈ Elkies28.K28C127.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum182 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum183 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum183 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137916) =
      [(25598, 2), (25599, 2), (25600, 2)])

/-- Fully split scalar CSR row 137917, above 294893. -/
theorem row_137917 : ordinaryPi (FullData.A.row (137917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294893) := ⟨Elkies28.K28Q020.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137917 : Fin 149155) 294893
    Elkies28.K28Q020.datum184.translatedRoot Elkies28.K28Q020.datum185.translatedRoot Elkies28.K28Q020.datum186.translatedRoot
    Elkies28.K28Q020.datum184.exponent Elkies28.K28Q020.datum185.exponent Elkies28.K28Q020.datum186.exponent
    Elkies28.K28Q020.datum184.root Elkies28.K28Q020.datum185.root Elkies28.K28Q020.datum186.root
    25601 25602 25603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum184 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum184 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum184 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum185 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum185 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum185 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum186 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum186 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum186 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137917) =
      [(25601, 2), (25602, 2), (25603, 2)])

/-- Fully split scalar CSR row 137918, above 294949. -/
theorem row_137918 : ordinaryPi (FullData.A.row (137918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294949) := ⟨Elkies28.K28Q020.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137918 : Fin 149155) 294949
    Elkies28.K28Q020.datum190.translatedRoot Elkies28.K28Q020.datum191.translatedRoot Elkies28.K28Q020.datum192.translatedRoot
    Elkies28.K28Q020.datum190.exponent Elkies28.K28Q020.datum191.exponent Elkies28.K28Q020.datum192.exponent
    Elkies28.K28Q020.datum190.root Elkies28.K28Q020.datum191.root Elkies28.K28Q020.datum192.root
    25607 25608 25609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum190 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum190 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum191 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum191 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum192 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum192 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137918) =
      [(25607, 2), (25608, 2), (25609, 2)])

/-- Fully split scalar CSR row 137919, above 294953. -/
theorem row_137919 : ordinaryPi (FullData.A.row (137919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294953) := ⟨Elkies28.K28Q020.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137919 : Fin 149155) 294953
    Elkies28.K28Q020.datum193.translatedRoot Elkies28.K28Q020.datum194.translatedRoot Elkies28.K28Q020.datum195.translatedRoot
    Elkies28.K28Q020.datum193.exponent Elkies28.K28Q020.datum194.exponent Elkies28.K28Q020.datum195.exponent
    Elkies28.K28Q020.datum193.root Elkies28.K28Q020.datum194.root Elkies28.K28Q020.datum195.root
    25610 25611 25612
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum193 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum193 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum194 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum194 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum195 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum195 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25612, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137919) =
      [(25610, 2), (25611, 2), (25612, 2)])

/-- Fully split scalar CSR row 137920, above 294979. -/
theorem row_137920 : ordinaryPi (FullData.A.row (137920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294979) := ⟨Elkies28.K28Q020.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137920 : Fin 149155) 294979
    Elkies28.K28Q020.datum196.translatedRoot Elkies28.K28Q020.datum197.translatedRoot Elkies28.K28Q020.datum198.translatedRoot
    Elkies28.K28Q020.datum196.exponent Elkies28.K28Q020.datum197.exponent Elkies28.K28Q020.datum198.exponent
    Elkies28.K28Q020.datum196.root Elkies28.K28Q020.datum197.root Elkies28.K28Q020.datum198.root
    25613 25614 25615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum196 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum196 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum197 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum197 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum198 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum198 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137920) =
      [(25613, 2), (25614, 2), (25615, 2)])

/-- Fully split scalar CSR row 137921, above 294989. -/
theorem row_137921 : ordinaryPi (FullData.A.row (137921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 294989) := ⟨Elkies28.K28Q020.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137921 : Fin 149155) 294989
    Elkies28.K28Q020.datum199.translatedRoot Elkies28.K28Q020.datum200.translatedRoot Elkies28.K28Q020.datum201.translatedRoot
    Elkies28.K28Q020.datum199.exponent Elkies28.K28Q020.datum200.exponent Elkies28.K28Q020.datum201.exponent
    Elkies28.K28Q020.datum199.root Elkies28.K28Q020.datum200.root Elkies28.K28Q020.datum201.root
    25616 25617 25618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum199 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum199 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum200 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum200 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum201 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum201 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137921) =
      [(25616, 2), (25617, 2), (25618, 2)])

/-- Fully split scalar CSR row 137922, above 295039. -/
theorem row_137922 : ordinaryPi (FullData.A.row (137922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295039) := ⟨Elkies28.K28Q020.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137922 : Fin 149155) 295039
    Elkies28.K28Q020.datum205.translatedRoot Elkies28.K28Q020.datum206.translatedRoot Elkies28.K28Q020.datum207.translatedRoot
    Elkies28.K28Q020.datum205.exponent Elkies28.K28Q020.datum206.exponent Elkies28.K28Q020.datum207.exponent
    Elkies28.K28Q020.datum205.root Elkies28.K28Q020.datum206.root Elkies28.K28Q020.datum207.root
    25622 25623 25624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum205 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum205 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum206 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum206 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum207 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum207 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137922) =
      [(25622, 2), (25623, 2), (25624, 2)])

/-- Fully split scalar CSR row 137923, above 295081. -/
theorem row_137923 : ordinaryPi (FullData.A.row (137923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295081) := ⟨Elkies28.K28Q020.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137923 : Fin 149155) 295081
    Elkies28.K28Q020.datum210.translatedRoot Elkies28.K28Q020.datum211.translatedRoot Elkies28.K28Q020.datum212.translatedRoot
    Elkies28.K28Q020.datum210.exponent Elkies28.K28Q020.datum211.exponent Elkies28.K28Q020.datum212.exponent
    Elkies28.K28Q020.datum210.root Elkies28.K28Q020.datum211.root Elkies28.K28Q020.datum212.root
    25627 25628 25629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum210 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum210 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum211 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum211 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum212 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum212 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137923) =
      [(25627, 2), (25628, 2), (25629, 2)])

/-- Fully split scalar CSR row 137924, above 295123. -/
theorem row_137924 : ordinaryPi (FullData.A.row (137924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295123) := ⟨Elkies28.K28Q020.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137924 : Fin 149155) 295123
    Elkies28.K28Q020.datum213.translatedRoot Elkies28.K28Q020.datum214.translatedRoot Elkies28.K28Q020.datum215.translatedRoot
    Elkies28.K28Q020.datum213.exponent Elkies28.K28Q020.datum214.exponent Elkies28.K28Q020.datum215.exponent
    Elkies28.K28Q020.datum213.root Elkies28.K28Q020.datum214.root Elkies28.K28Q020.datum215.root
    25630 25631 25632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum213 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum213 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum214 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum214 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum215 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum215 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137924) =
      [(25630, 2), (25631, 2), (25632, 2)])

/-- Fully split scalar CSR row 137925, above 295219. -/
theorem row_137925 : ordinaryPi (FullData.A.row (137925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295219) := ⟨Elkies28.K28Q020.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137925 : Fin 149155) 295219
    Elkies28.K28Q020.datum219.translatedRoot Elkies28.K28Q020.datum220.translatedRoot Elkies28.K28Q020.datum221.translatedRoot
    Elkies28.K28Q020.datum219.exponent Elkies28.K28Q020.datum220.exponent Elkies28.K28Q020.datum221.exponent
    Elkies28.K28Q020.datum219.root Elkies28.K28Q020.datum220.root Elkies28.K28Q020.datum221.root
    25636 25637 25638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum219 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum219 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum220 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum220 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum221 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum221 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137925) =
      [(25636, 2), (25637, 2), (25638, 2)])

/-- Fully split scalar CSR row 137926, above 295247. -/
theorem row_137926 : ordinaryPi (FullData.A.row (137926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295247) := ⟨Elkies28.K28Q020.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137926 : Fin 149155) 295247
    Elkies28.K28Q020.datum222.translatedRoot Elkies28.K28Q020.datum223.translatedRoot Elkies28.K28Q020.datum224.translatedRoot
    Elkies28.K28Q020.datum222.exponent Elkies28.K28Q020.datum223.exponent Elkies28.K28Q020.datum224.exponent
    Elkies28.K28Q020.datum222.root Elkies28.K28Q020.datum223.root Elkies28.K28Q020.datum224.root
    25639 25640 25641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum222 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum222 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum223 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum223 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum224 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum224 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137926) =
      [(25639, 2), (25640, 2), (25641, 2)])

/-- Fully split scalar CSR row 137927, above 295319. -/
theorem row_137927 : ordinaryPi (FullData.A.row (137927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295319) := ⟨Elkies28.K28Q020.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137927 : Fin 149155) 295319
    Elkies28.K28Q020.datum228.translatedRoot Elkies28.K28Q020.datum229.translatedRoot Elkies28.K28Q020.datum230.translatedRoot
    Elkies28.K28Q020.datum228.exponent Elkies28.K28Q020.datum229.exponent Elkies28.K28Q020.datum230.exponent
    Elkies28.K28Q020.datum228.root Elkies28.K28Q020.datum229.root Elkies28.K28Q020.datum230.root
    25645 25646 25647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum228 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum228 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum229 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum229 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum230 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum230 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137927) =
      [(25645, 2), (25646, 2), (25647, 2)])

/-- Fully split scalar CSR row 137928, above 295357. -/
theorem row_137928 : ordinaryPi (FullData.A.row (137928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295357) := ⟨Elkies28.K28Q020.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137928 : Fin 149155) 295357
    Elkies28.K28Q020.datum232.translatedRoot Elkies28.K28Q020.datum233.translatedRoot Elkies28.K28Q020.datum234.translatedRoot
    Elkies28.K28Q020.datum232.exponent Elkies28.K28Q020.datum233.exponent Elkies28.K28Q020.datum234.exponent
    Elkies28.K28Q020.datum232.root Elkies28.K28Q020.datum233.root Elkies28.K28Q020.datum234.root
    25649 25650 25651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum232 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum232 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum233 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum233 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum234 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum234 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137928) =
      [(25649, 2), (25650, 2), (25651, 2)])

/-- Fully split scalar CSR row 137929, above 295433. -/
theorem row_137929 : ordinaryPi (FullData.A.row (137929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295433) := ⟨Elkies28.K28Q020.datum238.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137929 : Fin 149155) 295433
    Elkies28.K28Q020.datum238.translatedRoot Elkies28.K28Q020.datum239.translatedRoot Elkies28.K28Q020.datum240.translatedRoot
    Elkies28.K28Q020.datum238.exponent Elkies28.K28Q020.datum239.exponent Elkies28.K28Q020.datum240.exponent
    Elkies28.K28Q020.datum238.root Elkies28.K28Q020.datum239.root Elkies28.K28Q020.datum240.root
    25655 25656 25657
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum238 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum238 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum238 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum239 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum239 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum239 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum240 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum240 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum240 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25657, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137929) =
      [(25655, 2), (25656, 2), (25657, 2)])

/-- Fully split scalar CSR row 137930, above 295541. -/
theorem row_137930 : ordinaryPi (FullData.A.row (137930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295541) := ⟨Elkies28.K28Q020.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137930 : Fin 149155) 295541
    Elkies28.K28Q020.datum243.translatedRoot Elkies28.K28Q020.datum244.translatedRoot Elkies28.K28Q020.datum245.translatedRoot
    Elkies28.K28Q020.datum243.exponent Elkies28.K28Q020.datum244.exponent Elkies28.K28Q020.datum245.exponent
    Elkies28.K28Q020.datum243.root Elkies28.K28Q020.datum244.root Elkies28.K28Q020.datum245.root
    25660 25661 25662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum243 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum243 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum244 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum244 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum245 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum245 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137930) =
      [(25660, 2), (25661, 2), (25662, 2)])

/-- Fully split scalar CSR row 137931, above 295663. -/
theorem row_137931 : ordinaryPi (FullData.A.row (137931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295663) := ⟨Elkies28.K28Q020.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137931 : Fin 149155) 295663
    Elkies28.K28Q020.datum247.translatedRoot Elkies28.K28Q020.datum248.translatedRoot Elkies28.K28Q020.datum249.translatedRoot
    Elkies28.K28Q020.datum247.exponent Elkies28.K28Q020.datum248.exponent Elkies28.K28Q020.datum249.exponent
    Elkies28.K28Q020.datum247.root Elkies28.K28Q020.datum248.root Elkies28.K28Q020.datum249.root
    25664 25665 25666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum247 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum247 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum247 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum248 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum248 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum248 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum249 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum249 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137931) =
      [(25664, 2), (25665, 2), (25666, 2)])

/-- Fully split scalar CSR row 137932, above 295777. -/
theorem row_137932 : ordinaryPi (FullData.A.row (137932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295777) := ⟨Elkies28.K28Q020.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137932 : Fin 149155) 295777
    Elkies28.K28Q020.datum256.translatedRoot Elkies28.K28Q020.datum257.translatedRoot Elkies28.K28Q020.datum258.translatedRoot
    Elkies28.K28Q020.datum256.exponent Elkies28.K28Q020.datum257.exponent Elkies28.K28Q020.datum258.exponent
    Elkies28.K28Q020.datum256.root Elkies28.K28Q020.datum257.root Elkies28.K28Q020.datum258.root
    25673 25674 25675
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum256 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum256 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum257 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum257 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum258 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum258 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25675, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137932) =
      [(25673, 2), (25674, 2), (25675, 2)])

/-- Fully split scalar CSR row 137933, above 295819. -/
theorem row_137933 : ordinaryPi (FullData.A.row (137933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295819) := ⟨Elkies28.K28Q020.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137933 : Fin 149155) 295819
    Elkies28.K28Q020.datum260.translatedRoot Elkies28.K28Q020.datum261.translatedRoot Elkies28.K28Q020.datum262.translatedRoot
    Elkies28.K28Q020.datum260.exponent Elkies28.K28Q020.datum261.exponent Elkies28.K28Q020.datum262.exponent
    Elkies28.K28Q020.datum260.root Elkies28.K28Q020.datum261.root Elkies28.K28Q020.datum262.root
    25677 25678 25679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum260 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum260 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum261 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum261 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum262 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum262 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum262 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137933) =
      [(25677, 2), (25678, 2), (25679, 2)])

/-- Fully split scalar CSR row 137934, above 295837. -/
theorem row_137934 : ordinaryPi (FullData.A.row (137934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295837) := ⟨Elkies28.K28Q020.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137934 : Fin 149155) 295837
    Elkies28.K28Q020.datum263.translatedRoot Elkies28.K28Q020.datum264.translatedRoot Elkies28.K28Q020.datum265.translatedRoot
    Elkies28.K28Q020.datum263.exponent Elkies28.K28Q020.datum264.exponent Elkies28.K28Q020.datum265.exponent
    Elkies28.K28Q020.datum263.root Elkies28.K28Q020.datum264.root Elkies28.K28Q020.datum265.root
    25680 25681 25682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum263 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum263 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum263 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum264 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum264 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum265 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum265 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137934) =
      [(25680, 2), (25681, 2), (25682, 2)])

/-- Fully split scalar CSR row 137935, above 295901. -/
theorem row_137935 : ordinaryPi (FullData.A.row (137935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295901) := ⟨Elkies28.K28Q020.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137935 : Fin 149155) 295901
    Elkies28.K28Q020.datum269.translatedRoot Elkies28.K28Q020.datum270.translatedRoot Elkies28.K28Q020.datum271.translatedRoot
    Elkies28.K28Q020.datum269.exponent Elkies28.K28Q020.datum270.exponent Elkies28.K28Q020.datum271.exponent
    Elkies28.K28Q020.datum269.root Elkies28.K28Q020.datum270.root Elkies28.K28Q020.datum271.root
    25686 25687 25688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum269 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum269 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum270 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum270 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum271 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum271 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137935) =
      [(25686, 2), (25687, 2), (25688, 2)])

/-- Fully split scalar CSR row 137936, above 295961. -/
theorem row_137936 : ordinaryPi (FullData.A.row (137936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 295961) := ⟨Elkies28.K28Q020.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137936 : Fin 149155) 295961
    Elkies28.K28Q020.datum276.translatedRoot Elkies28.K28Q020.datum277.translatedRoot Elkies28.K28Q020.datum278.translatedRoot
    Elkies28.K28Q020.datum276.exponent Elkies28.K28Q020.datum277.exponent Elkies28.K28Q020.datum278.exponent
    Elkies28.K28Q020.datum276.root Elkies28.K28Q020.datum277.root Elkies28.K28Q020.datum278.root
    25693 25694 25695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum276 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum276 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum276 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum277 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum277 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum278 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum278 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137936) =
      [(25693, 2), (25694, 2), (25695, 2)])

/-- Fully split scalar CSR row 137937, above 296027. -/
theorem row_137937 : ordinaryPi (FullData.A.row (137937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 296027) := ⟨Elkies28.K28Q020.datum280.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137937 : Fin 149155) 296027
    Elkies28.K28Q020.datum280.translatedRoot Elkies28.K28Q020.datum281.translatedRoot Elkies28.K28Q020.datum282.translatedRoot
    Elkies28.K28Q020.datum280.exponent Elkies28.K28Q020.datum281.exponent Elkies28.K28Q020.datum282.exponent
    Elkies28.K28Q020.datum280.root Elkies28.K28Q020.datum281.root Elkies28.K28Q020.datum282.root
    25697 25698 25699
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum280 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum280 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum280 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum281 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum281 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum282 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum282 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25699, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137937) =
      [(25697, 2), (25698, 2), (25699, 2)])

/-- Fully split scalar CSR row 137938, above 296041. -/
theorem row_137938 : ordinaryPi (FullData.A.row (137938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 296041) := ⟨Elkies28.K28Q020.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137938 : Fin 149155) 296041
    Elkies28.K28Q020.datum283.translatedRoot Elkies28.K28Q020.datum284.translatedRoot Elkies28.K28Q020.datum285.translatedRoot
    Elkies28.K28Q020.datum283.exponent Elkies28.K28Q020.datum284.exponent Elkies28.K28Q020.datum285.exponent
    Elkies28.K28Q020.datum283.root Elkies28.K28Q020.datum284.root Elkies28.K28Q020.datum285.root
    25700 25701 25702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum283 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum283 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum284 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum284 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum285 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum285 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum285 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137938) =
      [(25700, 2), (25701, 2), (25702, 2)])

/-- Fully split scalar CSR row 137939, above 296129. -/
theorem row_137939 : ordinaryPi (FullData.A.row (137939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 296129) := ⟨Elkies28.K28Q020.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137939 : Fin 149155) 296129
    Elkies28.K28Q020.datum291.translatedRoot Elkies28.K28Q020.datum292.translatedRoot Elkies28.K28Q020.datum293.translatedRoot
    Elkies28.K28Q020.datum291.exponent Elkies28.K28Q020.datum292.exponent Elkies28.K28Q020.datum293.exponent
    Elkies28.K28Q020.datum291.root Elkies28.K28Q020.datum292.root Elkies28.K28Q020.datum293.root
    25708 25709 25710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum291 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum291 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum292 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum292 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum293 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum293 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137939) =
      [(25708, 2), (25709, 2), (25710, 2)])

/-- Fully split scalar CSR row 137940, above 296213. -/
theorem row_137940 : ordinaryPi (FullData.A.row (137940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 296213) := ⟨Elkies28.K28Q020.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137940 : Fin 149155) 296213
    Elkies28.K28Q020.datum297.translatedRoot Elkies28.K28Q020.datum298.translatedRoot Elkies28.K28Q020.datum299.translatedRoot
    Elkies28.K28Q020.datum297.exponent Elkies28.K28Q020.datum298.exponent Elkies28.K28Q020.datum299.exponent
    Elkies28.K28Q020.datum297.root Elkies28.K28Q020.datum298.root Elkies28.K28Q020.datum299.root
    25714 25715 25716
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum297 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum297 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum297 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum298 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum298 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum298 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum299 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum299 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum299 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25716, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137940) =
      [(25714, 2), (25715, 2), (25716, 2)])

/-- Fully split scalar CSR row 137941, above 296221. -/
theorem row_137941 : ordinaryPi (FullData.A.row (137941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 296221) := ⟨Elkies28.K28Q020.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137941 : Fin 149155) 296221
    Elkies28.K28Q020.datum300.translatedRoot Elkies28.K28Q020.datum301.translatedRoot Elkies28.K28Q020.datum302.translatedRoot
    Elkies28.K28Q020.datum300.exponent Elkies28.K28Q020.datum301.exponent Elkies28.K28Q020.datum302.exponent
    Elkies28.K28Q020.datum300.root Elkies28.K28Q020.datum301.root Elkies28.K28Q020.datum302.root
    25717 25718 25719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum300 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum300 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum300 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum301 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum301 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum302 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum302 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum302 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137941) =
      [(25717, 2), (25718, 2), (25719, 2)])

/-- Fully split scalar CSR row 137942, above 296237. -/
theorem row_137942 : ordinaryPi (FullData.A.row (137942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 296237) := ⟨Elkies28.K28Q020.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137942 : Fin 149155) 296237
    Elkies28.K28Q020.datum303.translatedRoot Elkies28.K28Q020.datum304.translatedRoot Elkies28.K28Q020.datum305.translatedRoot
    Elkies28.K28Q020.datum303.exponent Elkies28.K28Q020.datum304.exponent Elkies28.K28Q020.datum305.exponent
    Elkies28.K28Q020.datum303.root Elkies28.K28Q020.datum304.root Elkies28.K28Q020.datum305.root
    25720 25721 25722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum303 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum303 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum304 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum304 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum305 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum305 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137942) =
      [(25720, 2), (25721, 2), (25722, 2)])

/-- Fully split scalar CSR row 137943, above 296353. -/
theorem row_137943 : ordinaryPi (FullData.A.row (137943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 296353) := ⟨Elkies28.K28Q020.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137943 : Fin 149155) 296353
    Elkies28.K28Q020.datum313.translatedRoot Elkies28.K28Q020.datum314.translatedRoot Elkies28.K28Q020.datum315.translatedRoot
    Elkies28.K28Q020.datum313.exponent Elkies28.K28Q020.datum314.exponent Elkies28.K28Q020.datum315.exponent
    Elkies28.K28Q020.datum313.root Elkies28.K28Q020.datum314.root Elkies28.K28Q020.datum315.root
    25730 25731 25732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum313 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum313 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum314 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum314 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum315 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum315 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137943) =
      [(25730, 2), (25731, 2), (25732, 2)])

/-- Fully split scalar CSR row 137944, above 296477. -/
theorem row_137944 : ordinaryPi (FullData.A.row (137944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 296477) := ⟨Elkies28.K28Q020.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137944 : Fin 149155) 296477
    Elkies28.K28Q020.datum319.translatedRoot Elkies28.K28Q020.datum320.translatedRoot Elkies28.K28Q020.datum321.translatedRoot
    Elkies28.K28Q020.datum319.exponent Elkies28.K28Q020.datum320.exponent Elkies28.K28Q020.datum321.exponent
    Elkies28.K28Q020.datum319.root Elkies28.K28Q020.datum320.root Elkies28.K28Q020.datum321.root
    25736 25737 25738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum319 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum319 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum320 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum320 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum321 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum321 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137944) =
      [(25736, 2), (25737, 2), (25738, 2)])

/-- Fully split scalar CSR row 137945, above 296479. -/
theorem row_137945 : ordinaryPi (FullData.A.row (137945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 296479) := ⟨Elkies28.K28Q020.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137945 : Fin 149155) 296479
    Elkies28.K28Q020.datum322.translatedRoot Elkies28.K28Q020.datum323.translatedRoot Elkies28.K28Q020.datum324.translatedRoot
    Elkies28.K28Q020.datum322.exponent Elkies28.K28Q020.datum323.exponent Elkies28.K28Q020.datum324.exponent
    Elkies28.K28Q020.datum322.root Elkies28.K28Q020.datum323.root Elkies28.K28Q020.datum324.root
    25739 25740 25741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum322 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum322 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum323 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum323 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum324 ∈ Elkies28.K28C128.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum324 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137945) =
      [(25739, 2), (25740, 2), (25741, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
