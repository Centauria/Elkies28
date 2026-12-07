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
/-- Fully split scalar CSR row 139646, above 427681. -/
theorem row_139646 : ordinaryPi (FullData.A.row (139646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427681) := ⟨Elkies28.K28Q046.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139646 : Fin 149155) 427681
    Elkies28.K28Q046.datum113.translatedRoot Elkies28.K28Q046.datum114.translatedRoot Elkies28.K28Q046.datum115.translatedRoot
    Elkies28.K28Q046.datum113.exponent Elkies28.K28Q046.datum114.exponent Elkies28.K28Q046.datum115.exponent
    Elkies28.K28Q046.datum113.root Elkies28.K28Q046.datum114.root Elkies28.K28Q046.datum115.root
    35930 35931 35932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum113 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum113 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum113 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum114 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum114 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum115 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum115 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139646) =
      [(35930, 2), (35931, 2), (35932, 2)])

/-- Fully split scalar CSR row 139647, above 427781. -/
theorem row_139647 : ordinaryPi (FullData.A.row (139647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427781) := ⟨Elkies28.K28Q046.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139647 : Fin 149155) 427781
    Elkies28.K28Q046.datum120.translatedRoot Elkies28.K28Q046.datum121.translatedRoot Elkies28.K28Q046.datum122.translatedRoot
    Elkies28.K28Q046.datum120.exponent Elkies28.K28Q046.datum121.exponent Elkies28.K28Q046.datum122.exponent
    Elkies28.K28Q046.datum120.root Elkies28.K28Q046.datum121.root Elkies28.K28Q046.datum122.root
    35937 35938 35939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum120 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum120 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum121 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum121 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum122 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum122 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139647) =
      [(35937, 2), (35938, 2), (35939, 2)])

/-- Fully split scalar CSR row 139648, above 427859. -/
theorem row_139648 : ordinaryPi (FullData.A.row (139648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427859) := ⟨Elkies28.K28Q046.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139648 : Fin 149155) 427859
    Elkies28.K28Q046.datum125.translatedRoot Elkies28.K28Q046.datum126.translatedRoot Elkies28.K28Q046.datum127.translatedRoot
    Elkies28.K28Q046.datum125.exponent Elkies28.K28Q046.datum126.exponent Elkies28.K28Q046.datum127.exponent
    Elkies28.K28Q046.datum125.root Elkies28.K28Q046.datum126.root Elkies28.K28Q046.datum127.root
    35942 35943 35944
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum125 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum125 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum126 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum126 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum126 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum127 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum127 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35944, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139648) =
      [(35942, 2), (35943, 2), (35944, 2)])

/-- Fully split scalar CSR row 139649, above 427883. -/
theorem row_139649 : ordinaryPi (FullData.A.row (139649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427883) := ⟨Elkies28.K28Q046.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139649 : Fin 149155) 427883
    Elkies28.K28Q046.datum129.translatedRoot Elkies28.K28Q046.datum130.translatedRoot Elkies28.K28Q046.datum131.translatedRoot
    Elkies28.K28Q046.datum129.exponent Elkies28.K28Q046.datum130.exponent Elkies28.K28Q046.datum131.exponent
    Elkies28.K28Q046.datum129.root Elkies28.K28Q046.datum130.root Elkies28.K28Q046.datum131.root
    35946 35947 35948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum129 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum129 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum130 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum130 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum130 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum131 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum131 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum131 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139649) =
      [(35946, 2), (35947, 2), (35948, 2)])

/-- Fully split scalar CSR row 139650, above 427949. -/
theorem row_139650 : ordinaryPi (FullData.A.row (139650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427949) := ⟨Elkies28.K28Q046.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139650 : Fin 149155) 427949
    Elkies28.K28Q046.datum134.translatedRoot Elkies28.K28Q046.datum135.translatedRoot Elkies28.K28Q046.datum136.translatedRoot
    Elkies28.K28Q046.datum134.exponent Elkies28.K28Q046.datum135.exponent Elkies28.K28Q046.datum136.exponent
    Elkies28.K28Q046.datum134.root Elkies28.K28Q046.datum135.root Elkies28.K28Q046.datum136.root
    35951 35952 35953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum134 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum134 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum134 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum135 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum135 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum136 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum136 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139650) =
      [(35951, 2), (35952, 2), (35953, 2)])

/-- Fully split scalar CSR row 139651, above 427969. -/
theorem row_139651 : ordinaryPi (FullData.A.row (139651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427969) := ⟨Elkies28.K28Q046.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139651 : Fin 149155) 427969
    Elkies28.K28Q046.datum138.translatedRoot Elkies28.K28Q046.datum139.translatedRoot Elkies28.K28Q046.datum140.translatedRoot
    Elkies28.K28Q046.datum138.exponent Elkies28.K28Q046.datum139.exponent Elkies28.K28Q046.datum140.exponent
    Elkies28.K28Q046.datum138.root Elkies28.K28Q046.datum139.root Elkies28.K28Q046.datum140.root
    35955 35956 35957
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum138 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum138 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum139 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum139 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum140 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum140 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35957, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139651) =
      [(35955, 2), (35956, 2), (35957, 2)])

/-- Fully split scalar CSR row 139652, above 427993. -/
theorem row_139652 : ordinaryPi (FullData.A.row (139652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427993) := ⟨Elkies28.K28Q046.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139652 : Fin 149155) 427993
    Elkies28.K28Q046.datum142.translatedRoot Elkies28.K28Q046.datum143.translatedRoot Elkies28.K28Q046.datum144.translatedRoot
    Elkies28.K28Q046.datum142.exponent Elkies28.K28Q046.datum143.exponent Elkies28.K28Q046.datum144.exponent
    Elkies28.K28Q046.datum142.root Elkies28.K28Q046.datum143.root Elkies28.K28Q046.datum144.root
    35959 35960 35961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum142 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum142 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum143 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum143 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum143 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum144 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum144 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum144 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139652) =
      [(35959, 2), (35960, 2), (35961, 2)])

/-- Fully split scalar CSR row 139653, above 428033. -/
theorem row_139653 : ordinaryPi (FullData.A.row (139653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 428033) := ⟨Elkies28.K28Q046.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139653 : Fin 149155) 428033
    Elkies28.K28Q046.datum146.translatedRoot Elkies28.K28Q046.datum147.translatedRoot Elkies28.K28Q046.datum148.translatedRoot
    Elkies28.K28Q046.datum146.exponent Elkies28.K28Q046.datum147.exponent Elkies28.K28Q046.datum148.exponent
    Elkies28.K28Q046.datum146.root Elkies28.K28Q046.datum147.root Elkies28.K28Q046.datum148.root
    35963 35964 35965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum146 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum146 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum147 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum147 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum148 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum148 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139653) =
      [(35963, 2), (35964, 2), (35965, 2)])

/-- Fully split scalar CSR row 139654, above 428041. -/
theorem row_139654 : ordinaryPi (FullData.A.row (139654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 428041) := ⟨Elkies28.K28Q046.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139654 : Fin 149155) 428041
    Elkies28.K28Q046.datum150.translatedRoot Elkies28.K28Q046.datum151.translatedRoot Elkies28.K28Q046.datum152.translatedRoot
    Elkies28.K28Q046.datum150.exponent Elkies28.K28Q046.datum151.exponent Elkies28.K28Q046.datum152.exponent
    Elkies28.K28Q046.datum150.root Elkies28.K28Q046.datum151.root Elkies28.K28Q046.datum152.root
    35967 35968 35969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum150 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum150 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum151 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum151 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum151 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum152 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum152 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum152 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139654) =
      [(35967, 2), (35968, 2), (35969, 2)])

/-- Fully split scalar CSR row 139655, above 428221. -/
theorem row_139655 : ordinaryPi (FullData.A.row (139655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 428221) := ⟨Elkies28.K28Q046.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139655 : Fin 149155) 428221
    Elkies28.K28Q046.datum160.translatedRoot Elkies28.K28Q046.datum161.translatedRoot Elkies28.K28Q046.datum162.translatedRoot
    Elkies28.K28Q046.datum160.exponent Elkies28.K28Q046.datum161.exponent Elkies28.K28Q046.datum162.exponent
    Elkies28.K28Q046.datum160.root Elkies28.K28Q046.datum161.root Elkies28.K28Q046.datum162.root
    35977 35978 35979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum160 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum160 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum161 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum161 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum162 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum162 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum162 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139655) =
      [(35977, 2), (35978, 2), (35979, 2)])

/-- Fully split scalar CSR row 139656, above 428227. -/
theorem row_139656 : ordinaryPi (FullData.A.row (139656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 428227) := ⟨Elkies28.K28Q046.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139656 : Fin 149155) 428227
    Elkies28.K28Q046.datum163.translatedRoot Elkies28.K28Q046.datum164.translatedRoot Elkies28.K28Q046.datum165.translatedRoot
    Elkies28.K28Q046.datum163.exponent Elkies28.K28Q046.datum164.exponent Elkies28.K28Q046.datum165.exponent
    Elkies28.K28Q046.datum163.root Elkies28.K28Q046.datum164.root Elkies28.K28Q046.datum165.root
    35980 35981 35982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum163 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum163 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum164 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum164 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum165 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum165 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139656) =
      [(35980, 2), (35981, 2), (35982, 2)])

/-- Fully split scalar CSR row 139657, above 428273. -/
theorem row_139657 : ordinaryPi (FullData.A.row (139657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 428273) := ⟨Elkies28.K28Q046.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139657 : Fin 149155) 428273
    Elkies28.K28Q046.datum167.translatedRoot Elkies28.K28Q046.datum168.translatedRoot Elkies28.K28Q046.datum169.translatedRoot
    Elkies28.K28Q046.datum167.exponent Elkies28.K28Q046.datum168.exponent Elkies28.K28Q046.datum169.exponent
    Elkies28.K28Q046.datum167.root Elkies28.K28Q046.datum168.root Elkies28.K28Q046.datum169.root
    35984 35985 35986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum167 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum167 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum168 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum168 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum168 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum169 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum169 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139657) =
      [(35984, 2), (35985, 2), (35986, 2)])

/-- Fully split scalar CSR row 139658, above 428579. -/
theorem row_139658 : ordinaryPi (FullData.A.row (139658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 428579) := ⟨Elkies28.K28Q046.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139658 : Fin 149155) 428579
    Elkies28.K28Q046.datum184.translatedRoot Elkies28.K28Q046.datum185.translatedRoot Elkies28.K28Q046.datum186.translatedRoot
    Elkies28.K28Q046.datum184.exponent Elkies28.K28Q046.datum185.exponent Elkies28.K28Q046.datum186.exponent
    Elkies28.K28Q046.datum184.root Elkies28.K28Q046.datum185.root Elkies28.K28Q046.datum186.root
    36001 36002 36003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum184 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum184 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum184 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum185 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum185 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum185 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum186 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum186 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum186 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139658) =
      [(36001, 2), (36002, 2), (36003, 2)])

/-- Fully split scalar CSR row 139659, above 428633. -/
theorem row_139659 : ordinaryPi (FullData.A.row (139659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 428633) := ⟨Elkies28.K28Q046.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139659 : Fin 149155) 428633
    Elkies28.K28Q046.datum187.translatedRoot Elkies28.K28Q046.datum188.translatedRoot Elkies28.K28Q046.datum189.translatedRoot
    Elkies28.K28Q046.datum187.exponent Elkies28.K28Q046.datum188.exponent Elkies28.K28Q046.datum189.exponent
    Elkies28.K28Q046.datum187.root Elkies28.K28Q046.datum188.root Elkies28.K28Q046.datum189.root
    36004 36005 36006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum187 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum187 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum187 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum188 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum188 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum188 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum189 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum189 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139659) =
      [(36004, 2), (36005, 2), (36006, 2)])

/-- Fully split scalar CSR row 139660, above 428663. -/
theorem row_139660 : ordinaryPi (FullData.A.row (139660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 428663) := ⟨Elkies28.K28Q046.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139660 : Fin 149155) 428663
    Elkies28.K28Q046.datum191.translatedRoot Elkies28.K28Q046.datum192.translatedRoot Elkies28.K28Q046.datum193.translatedRoot
    Elkies28.K28Q046.datum191.exponent Elkies28.K28Q046.datum192.exponent Elkies28.K28Q046.datum193.exponent
    Elkies28.K28Q046.datum191.root Elkies28.K28Q046.datum192.root Elkies28.K28Q046.datum193.root
    36008 36009 36010
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum191 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum191 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum192 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum192 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum193 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum193 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36010, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139660) =
      [(36008, 2), (36009, 2), (36010, 2)])

/-- Fully split scalar CSR row 139661, above 428741. -/
theorem row_139661 : ordinaryPi (FullData.A.row (139661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 428741) := ⟨Elkies28.K28Q046.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139661 : Fin 149155) 428741
    Elkies28.K28Q046.datum199.translatedRoot Elkies28.K28Q046.datum200.translatedRoot Elkies28.K28Q046.datum201.translatedRoot
    Elkies28.K28Q046.datum199.exponent Elkies28.K28Q046.datum200.exponent Elkies28.K28Q046.datum201.exponent
    Elkies28.K28Q046.datum199.root Elkies28.K28Q046.datum200.root Elkies28.K28Q046.datum201.root
    36016 36017 36018
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum199 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum199 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum200 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum200 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum201 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum201 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36018, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139661) =
      [(36016, 2), (36017, 2), (36018, 2)])

/-- Fully split scalar CSR row 139662, above 428777. -/
theorem row_139662 : ordinaryPi (FullData.A.row (139662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 428777) := ⟨Elkies28.K28Q046.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139662 : Fin 149155) 428777
    Elkies28.K28Q046.datum202.translatedRoot Elkies28.K28Q046.datum203.translatedRoot Elkies28.K28Q046.datum204.translatedRoot
    Elkies28.K28Q046.datum202.exponent Elkies28.K28Q046.datum203.exponent Elkies28.K28Q046.datum204.exponent
    Elkies28.K28Q046.datum202.root Elkies28.K28Q046.datum203.root Elkies28.K28Q046.datum204.root
    36019 36020 36021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum202 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum202 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum203 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum203 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum204 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum204 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139662) =
      [(36019, 2), (36020, 2), (36021, 2)])

/-- Fully split scalar CSR row 139663, above 429017. -/
theorem row_139663 : ordinaryPi (FullData.A.row (139663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429017) := ⟨Elkies28.K28Q046.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139663 : Fin 149155) 429017
    Elkies28.K28Q046.datum213.translatedRoot Elkies28.K28Q046.datum214.translatedRoot Elkies28.K28Q046.datum215.translatedRoot
    Elkies28.K28Q046.datum213.exponent Elkies28.K28Q046.datum214.exponent Elkies28.K28Q046.datum215.exponent
    Elkies28.K28Q046.datum213.root Elkies28.K28Q046.datum214.root Elkies28.K28Q046.datum215.root
    36030 36031 36032
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum213 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum213 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum214 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum214 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum215 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum215 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36032, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139663) =
      [(36030, 2), (36031, 2), (36032, 2)])

/-- Fully split scalar CSR row 139664, above 429043. -/
theorem row_139664 : ordinaryPi (FullData.A.row (139664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429043) := ⟨Elkies28.K28Q046.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139664 : Fin 149155) 429043
    Elkies28.K28Q046.datum216.translatedRoot Elkies28.K28Q046.datum217.translatedRoot Elkies28.K28Q046.datum218.translatedRoot
    Elkies28.K28Q046.datum216.exponent Elkies28.K28Q046.datum217.exponent Elkies28.K28Q046.datum218.exponent
    Elkies28.K28Q046.datum216.root Elkies28.K28Q046.datum217.root Elkies28.K28Q046.datum218.root
    36033 36034 36035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum216 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum216 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum217 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum217 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum218 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum218 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139664) =
      [(36033, 2), (36034, 2), (36035, 2)])

/-- Fully split scalar CSR row 139665, above 429119. -/
theorem row_139665 : ordinaryPi (FullData.A.row (139665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429119) := ⟨Elkies28.K28Q046.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139665 : Fin 149155) 429119
    Elkies28.K28Q046.datum222.translatedRoot Elkies28.K28Q046.datum223.translatedRoot Elkies28.K28Q046.datum224.translatedRoot
    Elkies28.K28Q046.datum222.exponent Elkies28.K28Q046.datum223.exponent Elkies28.K28Q046.datum224.exponent
    Elkies28.K28Q046.datum222.root Elkies28.K28Q046.datum223.root Elkies28.K28Q046.datum224.root
    36039 36040 36041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum222 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum222 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum223 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum223 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum224 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum224 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139665) =
      [(36039, 2), (36040, 2), (36041, 2)])

/-- Fully split scalar CSR row 139666, above 429161. -/
theorem row_139666 : ordinaryPi (FullData.A.row (139666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429161) := ⟨Elkies28.K28Q046.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139666 : Fin 149155) 429161
    Elkies28.K28Q046.datum227.translatedRoot Elkies28.K28Q046.datum228.translatedRoot Elkies28.K28Q046.datum229.translatedRoot
    Elkies28.K28Q046.datum227.exponent Elkies28.K28Q046.datum228.exponent Elkies28.K28Q046.datum229.exponent
    Elkies28.K28Q046.datum227.root Elkies28.K28Q046.datum228.root Elkies28.K28Q046.datum229.root
    36044 36045 36046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum227 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum227 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum228 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum228 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum229 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum229 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139666) =
      [(36044, 2), (36045, 2), (36046, 2)])

/-- Fully split scalar CSR row 139667, above 429277. -/
theorem row_139667 : ordinaryPi (FullData.A.row (139667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429277) := ⟨Elkies28.K28Q046.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139667 : Fin 149155) 429277
    Elkies28.K28Q046.datum237.translatedRoot Elkies28.K28Q046.datum238.translatedRoot Elkies28.K28Q046.datum239.translatedRoot
    Elkies28.K28Q046.datum237.exponent Elkies28.K28Q046.datum238.exponent Elkies28.K28Q046.datum239.exponent
    Elkies28.K28Q046.datum237.root Elkies28.K28Q046.datum238.root Elkies28.K28Q046.datum239.root
    36054 36055 36056
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum237 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum237 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum238 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum238 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum238 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum239 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum239 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum239 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36056, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139667) =
      [(36054, 2), (36055, 2), (36056, 2)])

/-- Fully split scalar CSR row 139668, above 429329. -/
theorem row_139668 : ordinaryPi (FullData.A.row (139668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429329) := ⟨Elkies28.K28Q046.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139668 : Fin 149155) 429329
    Elkies28.K28Q046.datum241.translatedRoot Elkies28.K28Q046.datum242.translatedRoot Elkies28.K28Q046.datum243.translatedRoot
    Elkies28.K28Q046.datum241.exponent Elkies28.K28Q046.datum242.exponent Elkies28.K28Q046.datum243.exponent
    Elkies28.K28Q046.datum241.root Elkies28.K28Q046.datum242.root Elkies28.K28Q046.datum243.root
    36058 36059 36060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum241 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum241 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum242 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum242 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum243 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum243 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139668) =
      [(36058, 2), (36059, 2), (36060, 2)])

/-- Fully split scalar CSR row 139669, above 429347. -/
theorem row_139669 : ordinaryPi (FullData.A.row (139669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429347) := ⟨Elkies28.K28Q046.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139669 : Fin 149155) 429347
    Elkies28.K28Q046.datum244.translatedRoot Elkies28.K28Q046.datum245.translatedRoot Elkies28.K28Q046.datum246.translatedRoot
    Elkies28.K28Q046.datum244.exponent Elkies28.K28Q046.datum245.exponent Elkies28.K28Q046.datum246.exponent
    Elkies28.K28Q046.datum244.root Elkies28.K28Q046.datum245.root Elkies28.K28Q046.datum246.root
    36061 36062 36063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum244 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum244 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum245 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum245 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum246 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum246 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139669) =
      [(36061, 2), (36062, 2), (36063, 2)])

/-- Fully split scalar CSR row 139670, above 429349. -/
theorem row_139670 : ordinaryPi (FullData.A.row (139670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429349) := ⟨Elkies28.K28Q046.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139670 : Fin 149155) 429349
    Elkies28.K28Q046.datum247.translatedRoot Elkies28.K28Q046.datum248.translatedRoot Elkies28.K28Q046.datum249.translatedRoot
    Elkies28.K28Q046.datum247.exponent Elkies28.K28Q046.datum248.exponent Elkies28.K28Q046.datum249.exponent
    Elkies28.K28Q046.datum247.root Elkies28.K28Q046.datum248.root Elkies28.K28Q046.datum249.root
    36064 36065 36066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum247 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum247 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum247 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum248 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum248 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum248 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum249 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum249 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139670) =
      [(36064, 2), (36065, 2), (36066, 2)])

/-- Fully split scalar CSR row 139671, above 429361. -/
theorem row_139671 : ordinaryPi (FullData.A.row (139671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429361) := ⟨Elkies28.K28Q046.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139671 : Fin 149155) 429361
    Elkies28.K28Q046.datum250.translatedRoot Elkies28.K28Q046.datum251.translatedRoot Elkies28.K28Q046.datum252.translatedRoot
    Elkies28.K28Q046.datum250.exponent Elkies28.K28Q046.datum251.exponent Elkies28.K28Q046.datum252.exponent
    Elkies28.K28Q046.datum250.root Elkies28.K28Q046.datum251.root Elkies28.K28Q046.datum252.root
    36067 36068 36069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum250 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum250 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum251 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum251 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum252 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum252 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139671) =
      [(36067, 2), (36068, 2), (36069, 2)])

/-- Fully split scalar CSR row 139672, above 429367. -/
theorem row_139672 : ordinaryPi (FullData.A.row (139672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429367) := ⟨Elkies28.K28Q046.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139672 : Fin 149155) 429367
    Elkies28.K28Q046.datum253.translatedRoot Elkies28.K28Q046.datum254.translatedRoot Elkies28.K28Q046.datum255.translatedRoot
    Elkies28.K28Q046.datum253.exponent Elkies28.K28Q046.datum254.exponent Elkies28.K28Q046.datum255.exponent
    Elkies28.K28Q046.datum253.root Elkies28.K28Q046.datum254.root Elkies28.K28Q046.datum255.root
    36070 36071 36072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum253 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum253 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum254 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum254 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum255 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum255 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139672) =
      [(36070, 2), (36071, 2), (36072, 2)])

/-- Fully split scalar CSR row 139673, above 429431. -/
theorem row_139673 : ordinaryPi (FullData.A.row (139673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429431) := ⟨Elkies28.K28Q046.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139673 : Fin 149155) 429431
    Elkies28.K28Q046.datum260.translatedRoot Elkies28.K28Q046.datum261.translatedRoot Elkies28.K28Q046.datum262.translatedRoot
    Elkies28.K28Q046.datum260.exponent Elkies28.K28Q046.datum261.exponent Elkies28.K28Q046.datum262.exponent
    Elkies28.K28Q046.datum260.root Elkies28.K28Q046.datum261.root Elkies28.K28Q046.datum262.root
    36077 36078 36079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum260 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum260 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum261 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum261 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum262 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum262 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum262 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139673) =
      [(36077, 2), (36078, 2), (36079, 2)])

/-- Fully split scalar CSR row 139674, above 429563. -/
theorem row_139674 : ordinaryPi (FullData.A.row (139674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429563) := ⟨Elkies28.K28Q046.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139674 : Fin 149155) 429563
    Elkies28.K28Q046.datum269.translatedRoot Elkies28.K28Q046.datum270.translatedRoot Elkies28.K28Q046.datum271.translatedRoot
    Elkies28.K28Q046.datum269.exponent Elkies28.K28Q046.datum270.exponent Elkies28.K28Q046.datum271.exponent
    Elkies28.K28Q046.datum269.root Elkies28.K28Q046.datum270.root Elkies28.K28Q046.datum271.root
    36086 36087 36088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum269 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum269 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum270 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum270 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum271 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum271 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139674) =
      [(36086, 2), (36087, 2), (36088, 2)])

/-- Fully split scalar CSR row 139675, above 429643. -/
theorem row_139675 : ordinaryPi (FullData.A.row (139675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429643) := ⟨Elkies28.K28Q046.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139675 : Fin 149155) 429643
    Elkies28.K28Q046.datum274.translatedRoot Elkies28.K28Q046.datum275.translatedRoot Elkies28.K28Q046.datum276.translatedRoot
    Elkies28.K28Q046.datum274.exponent Elkies28.K28Q046.datum275.exponent Elkies28.K28Q046.datum276.exponent
    Elkies28.K28Q046.datum274.root Elkies28.K28Q046.datum275.root Elkies28.K28Q046.datum276.root
    36091 36092 36093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum274 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum274 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum275 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum275 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum275 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum276 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum276 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum276 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139675) =
      [(36091, 2), (36092, 2), (36093, 2)])

/-- Fully split scalar CSR row 139676, above 429659. -/
theorem row_139676 : ordinaryPi (FullData.A.row (139676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429659) := ⟨Elkies28.K28Q046.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139676 : Fin 149155) 429659
    Elkies28.K28Q046.datum277.translatedRoot Elkies28.K28Q046.datum278.translatedRoot Elkies28.K28Q046.datum279.translatedRoot
    Elkies28.K28Q046.datum277.exponent Elkies28.K28Q046.datum278.exponent Elkies28.K28Q046.datum279.exponent
    Elkies28.K28Q046.datum277.root Elkies28.K28Q046.datum278.root Elkies28.K28Q046.datum279.root
    36094 36095 36096
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum277 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum277 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum278 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum278 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum279 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum279 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36096, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139676) =
      [(36094, 2), (36095, 2), (36096, 2)])

/-- Fully split scalar CSR row 139677, above 429679. -/
theorem row_139677 : ordinaryPi (FullData.A.row (139677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429679) := ⟨Elkies28.K28Q046.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139677 : Fin 149155) 429679
    Elkies28.K28Q046.datum282.translatedRoot Elkies28.K28Q046.datum283.translatedRoot Elkies28.K28Q046.datum284.translatedRoot
    Elkies28.K28Q046.datum282.exponent Elkies28.K28Q046.datum283.exponent Elkies28.K28Q046.datum284.exponent
    Elkies28.K28Q046.datum282.root Elkies28.K28Q046.datum283.root Elkies28.K28Q046.datum284.root
    36099 36100 36101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum282 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum282 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum283 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum283 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum284 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum284 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139677) =
      [(36099, 2), (36100, 2), (36101, 2)])

/-- Fully split scalar CSR row 139678, above 429851. -/
theorem row_139678 : ordinaryPi (FullData.A.row (139678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429851) := ⟨Elkies28.K28Q046.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139678 : Fin 149155) 429851
    Elkies28.K28Q046.datum293.translatedRoot Elkies28.K28Q046.datum294.translatedRoot Elkies28.K28Q046.datum295.translatedRoot
    Elkies28.K28Q046.datum293.exponent Elkies28.K28Q046.datum294.exponent Elkies28.K28Q046.datum295.exponent
    Elkies28.K28Q046.datum293.root Elkies28.K28Q046.datum294.root Elkies28.K28Q046.datum295.root
    36110 36111 36112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum293 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum293 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum294 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum294 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum295 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum295 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum295 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139678) =
      [(36110, 2), (36111, 2), (36112, 2)])

/-- Fully split scalar CSR row 139679, above 429853. -/
theorem row_139679 : ordinaryPi (FullData.A.row (139679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429853) := ⟨Elkies28.K28Q046.datum296.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139679 : Fin 149155) 429853
    Elkies28.K28Q046.datum296.translatedRoot Elkies28.K28Q046.datum297.translatedRoot Elkies28.K28Q046.datum298.translatedRoot
    Elkies28.K28Q046.datum296.exponent Elkies28.K28Q046.datum297.exponent Elkies28.K28Q046.datum298.exponent
    Elkies28.K28Q046.datum296.root Elkies28.K28Q046.datum297.root Elkies28.K28Q046.datum298.root
    36113 36114 36115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum296 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum296 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum296 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum297 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum297 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum297 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum298 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum298 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum298 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139679) =
      [(36113, 2), (36114, 2), (36115, 2)])

/-- Fully split scalar CSR row 139680, above 429911. -/
theorem row_139680 : ordinaryPi (FullData.A.row (139680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429911) := ⟨Elkies28.K28Q046.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139680 : Fin 149155) 429911
    Elkies28.K28Q046.datum302.translatedRoot Elkies28.K28Q046.datum303.translatedRoot Elkies28.K28Q046.datum304.translatedRoot
    Elkies28.K28Q046.datum302.exponent Elkies28.K28Q046.datum303.exponent Elkies28.K28Q046.datum304.exponent
    Elkies28.K28Q046.datum302.root Elkies28.K28Q046.datum303.root Elkies28.K28Q046.datum304.root
    36119 36120 36121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum302 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum302 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum302 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum303 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum303 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum304 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum304 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139680) =
      [(36119, 2), (36120, 2), (36121, 2)])

/-- Fully split scalar CSR row 139681, above 429917. -/
theorem row_139681 : ordinaryPi (FullData.A.row (139681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 429917) := ⟨Elkies28.K28Q046.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139681 : Fin 149155) 429917
    Elkies28.K28Q046.datum305.translatedRoot Elkies28.K28Q046.datum306.translatedRoot Elkies28.K28Q046.datum307.translatedRoot
    Elkies28.K28Q046.datum305.exponent Elkies28.K28Q046.datum306.exponent Elkies28.K28Q046.datum307.exponent
    Elkies28.K28Q046.datum305.root Elkies28.K28Q046.datum306.root Elkies28.K28Q046.datum307.root
    36122 36123 36124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum305 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum305 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum306 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum306 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum307 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum307 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum307 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139681) =
      [(36122, 2), (36123, 2), (36124, 2)])

/-- Fully split scalar CSR row 139682, above 430139. -/
theorem row_139682 : ordinaryPi (FullData.A.row (139682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 430139) := ⟨Elkies28.K28Q046.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139682 : Fin 149155) 430139
    Elkies28.K28Q046.datum317.translatedRoot Elkies28.K28Q046.datum318.translatedRoot Elkies28.K28Q046.datum319.translatedRoot
    Elkies28.K28Q046.datum317.exponent Elkies28.K28Q046.datum318.exponent Elkies28.K28Q046.datum319.exponent
    Elkies28.K28Q046.datum317.root Elkies28.K28Q046.datum318.root Elkies28.K28Q046.datum319.root
    36134 36135 36136
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum317 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum317 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum318 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum318 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum319 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum319 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36136, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139682) =
      [(36134, 2), (36135, 2), (36136, 2)])

/-- Fully split scalar CSR row 139683, above 430303. -/
theorem row_139683 : ordinaryPi (FullData.A.row (139683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 430303) := ⟨Elkies28.K28Q046.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139683 : Fin 149155) 430303
    Elkies28.K28Q046.datum325.translatedRoot Elkies28.K28Q046.datum326.translatedRoot Elkies28.K28Q046.datum327.translatedRoot
    Elkies28.K28Q046.datum325.exponent Elkies28.K28Q046.datum326.exponent Elkies28.K28Q046.datum327.exponent
    Elkies28.K28Q046.datum325.root Elkies28.K28Q046.datum326.root Elkies28.K28Q046.datum327.root
    36142 36143 36144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum325 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum325 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum326 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum326 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum326 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum327 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum327 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139683) =
      [(36142, 2), (36143, 2), (36144, 2)])

/-- Fully split scalar CSR row 139684, above 430333. -/
theorem row_139684 : ordinaryPi (FullData.A.row (139684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 430333) := ⟨Elkies28.K28Q046.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139684 : Fin 149155) 430333
    Elkies28.K28Q046.datum329.translatedRoot Elkies28.K28Q046.datum330.translatedRoot Elkies28.K28Q046.datum331.translatedRoot
    Elkies28.K28Q046.datum329.exponent Elkies28.K28Q046.datum330.exponent Elkies28.K28Q046.datum331.exponent
    Elkies28.K28Q046.datum329.root Elkies28.K28Q046.datum330.root Elkies28.K28Q046.datum331.root
    36146 36147 36148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum329 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum329 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum330 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum330 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum331 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum331 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139684) =
      [(36146, 2), (36147, 2), (36148, 2)])

/-- Fully split scalar CSR row 139685, above 430663. -/
theorem row_139685 : ordinaryPi (FullData.A.row (139685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 430663) := ⟨Elkies28.K28Q046.datum345.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139685 : Fin 149155) 430663
    Elkies28.K28Q046.datum345.translatedRoot Elkies28.K28Q046.datum346.translatedRoot Elkies28.K28Q046.datum347.translatedRoot
    Elkies28.K28Q046.datum345.exponent Elkies28.K28Q046.datum346.exponent Elkies28.K28Q046.datum347.exponent
    Elkies28.K28Q046.datum345.root Elkies28.K28Q046.datum346.root Elkies28.K28Q046.datum347.root
    36162 36163 36164
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum345 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum345 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum346 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum346 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum347 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum347 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36164, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139685) =
      [(36162, 2), (36163, 2), (36164, 2)])

/-- Fully split scalar CSR row 139686, above 430691. -/
theorem row_139686 : ordinaryPi (FullData.A.row (139686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 430691) := ⟨Elkies28.K28Q046.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139686 : Fin 149155) 430691
    Elkies28.K28Q046.datum348.translatedRoot Elkies28.K28Q046.datum349.translatedRoot Elkies28.K28Q046.datum350.translatedRoot
    Elkies28.K28Q046.datum348.exponent Elkies28.K28Q046.datum349.exponent Elkies28.K28Q046.datum350.exponent
    Elkies28.K28Q046.datum348.root Elkies28.K28Q046.datum349.root Elkies28.K28Q046.datum350.root
    36165 36166 36167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum348 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum348 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum349 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum349 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum350 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum350 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139686) =
      [(36165, 2), (36166, 2), (36167, 2)])

/-- Fully split scalar CSR row 139687, above 430741. -/
theorem row_139687 : ordinaryPi (FullData.A.row (139687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 430741) := ⟨Elkies28.K28Q046.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139687 : Fin 149155) 430741
    Elkies28.K28Q046.datum355.translatedRoot Elkies28.K28Q046.datum356.translatedRoot Elkies28.K28Q046.datum357.translatedRoot
    Elkies28.K28Q046.datum355.exponent Elkies28.K28Q046.datum356.exponent Elkies28.K28Q046.datum357.exponent
    Elkies28.K28Q046.datum355.root Elkies28.K28Q046.datum356.root Elkies28.K28Q046.datum357.root
    36172 36173 36174
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum355 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum355 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum356 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum356 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum357 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum357 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36174, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139687) =
      [(36172, 2), (36173, 2), (36174, 2)])

/-- Fully split scalar CSR row 139688, above 430907. -/
theorem row_139688 : ordinaryPi (FullData.A.row (139688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 430907) := ⟨Elkies28.K28Q046.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139688 : Fin 149155) 430907
    Elkies28.K28Q046.datum373.translatedRoot Elkies28.K28Q046.datum374.translatedRoot Elkies28.K28Q046.datum375.translatedRoot
    Elkies28.K28Q046.datum373.exponent Elkies28.K28Q046.datum374.exponent Elkies28.K28Q046.datum375.exponent
    Elkies28.K28Q046.datum373.root Elkies28.K28Q046.datum374.root Elkies28.K28Q046.datum375.root
    36190 36191 36192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum373 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum373 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum374 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum374 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum375 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum375 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139688) =
      [(36190, 2), (36191, 2), (36192, 2)])

/-- Fully split scalar CSR row 139689, above 430979. -/
theorem row_139689 : ordinaryPi (FullData.A.row (139689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 430979) := ⟨Elkies28.K28Q046.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139689 : Fin 149155) 430979
    Elkies28.K28Q046.datum378.translatedRoot Elkies28.K28Q046.datum379.translatedRoot Elkies28.K28Q046.datum380.translatedRoot
    Elkies28.K28Q046.datum378.exponent Elkies28.K28Q046.datum379.exponent Elkies28.K28Q046.datum380.exponent
    Elkies28.K28Q046.datum378.root Elkies28.K28Q046.datum379.root Elkies28.K28Q046.datum380.root
    36195 36196 36197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum378 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum378 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum379 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum379 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum380 ∈ Elkies28.K28C180.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum380 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139689) =
      [(36195, 2), (36196, 2), (36197, 2)])

/-- Fully split scalar CSR row 139690, above 431141. -/
theorem row_139690 : ordinaryPi (FullData.A.row (139690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 431141) := ⟨Elkies28.K28Q046.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139690 : Fin 149155) 431141
    Elkies28.K28Q046.datum386.translatedRoot Elkies28.K28Q046.datum387.translatedRoot Elkies28.K28Q046.datum388.translatedRoot
    Elkies28.K28Q046.datum386.exponent Elkies28.K28Q046.datum387.exponent Elkies28.K28Q046.datum388.exponent
    Elkies28.K28Q046.datum386.root Elkies28.K28Q046.datum387.root Elkies28.K28Q046.datum388.root
    36203 36204 36205
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum386 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum386 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum387 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum387 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum388 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum388 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36205, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139690) =
      [(36203, 2), (36204, 2), (36205, 2)])

/-- Fully split scalar CSR row 139691, above 431269. -/
theorem row_139691 : ordinaryPi (FullData.A.row (139691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 431269) := ⟨Elkies28.K28Q046.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139691 : Fin 149155) 431269
    Elkies28.K28Q046.datum394.translatedRoot Elkies28.K28Q046.datum395.translatedRoot Elkies28.K28Q046.datum396.translatedRoot
    Elkies28.K28Q046.datum394.exponent Elkies28.K28Q046.datum395.exponent Elkies28.K28Q046.datum396.exponent
    Elkies28.K28Q046.datum394.root Elkies28.K28Q046.datum395.root Elkies28.K28Q046.datum396.root
    36211 36212 36213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum394 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum394 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum395 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum395 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum395 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum396 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum396 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139691) =
      [(36211, 2), (36212, 2), (36213, 2)])

/-- Fully split scalar CSR row 139692, above 431441. -/
theorem row_139692 : ordinaryPi (FullData.A.row (139692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 431441) := ⟨Elkies28.K28Q047.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139692 : Fin 149155) 431441
    Elkies28.K28Q047.datum004.translatedRoot Elkies28.K28Q047.datum005.translatedRoot Elkies28.K28Q047.datum006.translatedRoot
    Elkies28.K28Q047.datum004.exponent Elkies28.K28Q047.datum005.exponent Elkies28.K28Q047.datum006.exponent
    Elkies28.K28Q047.datum004.root Elkies28.K28Q047.datum005.root Elkies28.K28Q047.datum006.root
    36221 36222 36223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum004 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum004 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum005 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum005 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum006 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum006 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139692) =
      [(36221, 2), (36222, 2), (36223, 2)])

/-- Fully split scalar CSR row 139693, above 431521. -/
theorem row_139693 : ordinaryPi (FullData.A.row (139693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 431521) := ⟨Elkies28.K28Q047.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139693 : Fin 149155) 431521
    Elkies28.K28Q047.datum009.translatedRoot Elkies28.K28Q047.datum010.translatedRoot Elkies28.K28Q047.datum011.translatedRoot
    Elkies28.K28Q047.datum009.exponent Elkies28.K28Q047.datum010.exponent Elkies28.K28Q047.datum011.exponent
    Elkies28.K28Q047.datum009.root Elkies28.K28Q047.datum010.root Elkies28.K28Q047.datum011.root
    36226 36227 36228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum009 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum009 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum010 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum010 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum010 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum011 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum011 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139693) =
      [(36226, 2), (36227, 2), (36228, 2)])

/-- Fully split scalar CSR row 139694, above 431581. -/
theorem row_139694 : ordinaryPi (FullData.A.row (139694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 431581) := ⟨Elkies28.K28Q047.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139694 : Fin 149155) 431581
    Elkies28.K28Q047.datum014.translatedRoot Elkies28.K28Q047.datum015.translatedRoot Elkies28.K28Q047.datum016.translatedRoot
    Elkies28.K28Q047.datum014.exponent Elkies28.K28Q047.datum015.exponent Elkies28.K28Q047.datum016.exponent
    Elkies28.K28Q047.datum014.root Elkies28.K28Q047.datum015.root Elkies28.K28Q047.datum016.root
    36231 36232 36233
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum014 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum014 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum015 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum015 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum016 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum016 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36233, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139694) =
      [(36231, 2), (36232, 2), (36233, 2)])

/-- Fully split scalar CSR row 139695, above 431603. -/
theorem row_139695 : ordinaryPi (FullData.A.row (139695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 431603) := ⟨Elkies28.K28Q047.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139695 : Fin 149155) 431603
    Elkies28.K28Q047.datum018.translatedRoot Elkies28.K28Q047.datum019.translatedRoot Elkies28.K28Q047.datum020.translatedRoot
    Elkies28.K28Q047.datum018.exponent Elkies28.K28Q047.datum019.exponent Elkies28.K28Q047.datum020.exponent
    Elkies28.K28Q047.datum018.root Elkies28.K28Q047.datum019.root Elkies28.K28Q047.datum020.root
    36235 36236 36237
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum018 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum018 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum018 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum019 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum019 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum020 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum020 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36237, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139695) =
      [(36235, 2), (36236, 2), (36237, 2)])

/-- Fully split scalar CSR row 139696, above 431659. -/
theorem row_139696 : ordinaryPi (FullData.A.row (139696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 431659) := ⟨Elkies28.K28Q047.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139696 : Fin 149155) 431659
    Elkies28.K28Q047.datum023.translatedRoot Elkies28.K28Q047.datum024.translatedRoot Elkies28.K28Q047.datum025.translatedRoot
    Elkies28.K28Q047.datum023.exponent Elkies28.K28Q047.datum024.exponent Elkies28.K28Q047.datum025.exponent
    Elkies28.K28Q047.datum023.root Elkies28.K28Q047.datum024.root Elkies28.K28Q047.datum025.root
    36240 36241 36242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum023 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum023 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum024 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum024 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum025 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum025 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139696) =
      [(36240, 2), (36241, 2), (36242, 2)])

/-- Fully split scalar CSR row 139697, above 431777. -/
theorem row_139697 : ordinaryPi (FullData.A.row (139697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 431777) := ⟨Elkies28.K28Q047.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139697 : Fin 149155) 431777
    Elkies28.K28Q047.datum030.translatedRoot Elkies28.K28Q047.datum031.translatedRoot Elkies28.K28Q047.datum032.translatedRoot
    Elkies28.K28Q047.datum030.exponent Elkies28.K28Q047.datum031.exponent Elkies28.K28Q047.datum032.exponent
    Elkies28.K28Q047.datum030.root Elkies28.K28Q047.datum031.root Elkies28.K28Q047.datum032.root
    36247 36248 36249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum030 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum030 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum030 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum031 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum031 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum032 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum032 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum032 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139697) =
      [(36247, 2), (36248, 2), (36249, 2)])

/-- Fully split scalar CSR row 139698, above 431833. -/
theorem row_139698 : ordinaryPi (FullData.A.row (139698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 431833) := ⟨Elkies28.K28Q047.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139698 : Fin 149155) 431833
    Elkies28.K28Q047.datum036.translatedRoot Elkies28.K28Q047.datum037.translatedRoot Elkies28.K28Q047.datum038.translatedRoot
    Elkies28.K28Q047.datum036.exponent Elkies28.K28Q047.datum037.exponent Elkies28.K28Q047.datum038.exponent
    Elkies28.K28Q047.datum036.root Elkies28.K28Q047.datum037.root Elkies28.K28Q047.datum038.root
    36253 36254 36255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum036 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum036 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum037 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum037 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum038 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum038 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139698) =
      [(36253, 2), (36254, 2), (36255, 2)])

/-- Fully split scalar CSR row 139699, above 431869. -/
theorem row_139699 : ordinaryPi (FullData.A.row (139699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 431869) := ⟨Elkies28.K28Q047.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139699 : Fin 149155) 431869
    Elkies28.K28Q047.datum041.translatedRoot Elkies28.K28Q047.datum042.translatedRoot Elkies28.K28Q047.datum043.translatedRoot
    Elkies28.K28Q047.datum041.exponent Elkies28.K28Q047.datum042.exponent Elkies28.K28Q047.datum043.exponent
    Elkies28.K28Q047.datum041.root Elkies28.K28Q047.datum042.root Elkies28.K28Q047.datum043.root
    36258 36259 36260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum041 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum041 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum041 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum042 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum042 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum042 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum043 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum043 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139699) =
      [(36258, 2), (36259, 2), (36260, 2)])

/-- Fully split scalar CSR row 139700, above 431887. -/
theorem row_139700 : ordinaryPi (FullData.A.row (139700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 431887) := ⟨Elkies28.K28Q047.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139700 : Fin 149155) 431887
    Elkies28.K28Q047.datum045.translatedRoot Elkies28.K28Q047.datum046.translatedRoot Elkies28.K28Q047.datum047.translatedRoot
    Elkies28.K28Q047.datum045.exponent Elkies28.K28Q047.datum046.exponent Elkies28.K28Q047.datum047.exponent
    Elkies28.K28Q047.datum045.root Elkies28.K28Q047.datum046.root Elkies28.K28Q047.datum047.root
    36262 36263 36264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum045 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum045 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum045 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum046 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum046 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum046 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum047 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum047 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139700) =
      [(36262, 2), (36263, 2), (36264, 2)])

/-- Fully split scalar CSR row 139701, above 432067. -/
theorem row_139701 : ordinaryPi (FullData.A.row (139701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432067) := ⟨Elkies28.K28Q047.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139701 : Fin 149155) 432067
    Elkies28.K28Q047.datum057.translatedRoot Elkies28.K28Q047.datum058.translatedRoot Elkies28.K28Q047.datum059.translatedRoot
    Elkies28.K28Q047.datum057.exponent Elkies28.K28Q047.datum058.exponent Elkies28.K28Q047.datum059.exponent
    Elkies28.K28Q047.datum057.root Elkies28.K28Q047.datum058.root Elkies28.K28Q047.datum059.root
    36274 36275 36276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum057 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum057 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum058 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum058 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum059 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum059 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139701) =
      [(36274, 2), (36275, 2), (36276, 2)])

/-- Fully split scalar CSR row 139702, above 432143. -/
theorem row_139702 : ordinaryPi (FullData.A.row (139702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432143) := ⟨Elkies28.K28Q047.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139702 : Fin 149155) 432143
    Elkies28.K28Q047.datum065.translatedRoot Elkies28.K28Q047.datum066.translatedRoot Elkies28.K28Q047.datum067.translatedRoot
    Elkies28.K28Q047.datum065.exponent Elkies28.K28Q047.datum066.exponent Elkies28.K28Q047.datum067.exponent
    Elkies28.K28Q047.datum065.root Elkies28.K28Q047.datum066.root Elkies28.K28Q047.datum067.root
    36282 36283 36284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum065 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum065 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum066 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum066 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum067 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum067 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139702) =
      [(36282, 2), (36283, 2), (36284, 2)])

/-- Fully split scalar CSR row 139703, above 432161. -/
theorem row_139703 : ordinaryPi (FullData.A.row (139703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432161) := ⟨Elkies28.K28Q047.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139703 : Fin 149155) 432161
    Elkies28.K28Q047.datum068.translatedRoot Elkies28.K28Q047.datum069.translatedRoot Elkies28.K28Q047.datum070.translatedRoot
    Elkies28.K28Q047.datum068.exponent Elkies28.K28Q047.datum069.exponent Elkies28.K28Q047.datum070.exponent
    Elkies28.K28Q047.datum068.root Elkies28.K28Q047.datum069.root Elkies28.K28Q047.datum070.root
    36285 36286 36287
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum068 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum068 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum069 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum069 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum070 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum070 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36287, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139703) =
      [(36285, 2), (36286, 2), (36287, 2)])

/-- Fully split scalar CSR row 139704, above 432287. -/
theorem row_139704 : ordinaryPi (FullData.A.row (139704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432287) := ⟨Elkies28.K28Q047.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139704 : Fin 149155) 432287
    Elkies28.K28Q047.datum076.translatedRoot Elkies28.K28Q047.datum077.translatedRoot Elkies28.K28Q047.datum078.translatedRoot
    Elkies28.K28Q047.datum076.exponent Elkies28.K28Q047.datum077.exponent Elkies28.K28Q047.datum078.exponent
    Elkies28.K28Q047.datum076.root Elkies28.K28Q047.datum077.root Elkies28.K28Q047.datum078.root
    36293 36294 36295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum076 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum076 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum077 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum077 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum078 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum078 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139704) =
      [(36293, 2), (36294, 2), (36295, 2)])

/-- Fully split scalar CSR row 139705, above 432301. -/
theorem row_139705 : ordinaryPi (FullData.A.row (139705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432301) := ⟨Elkies28.K28Q047.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139705 : Fin 149155) 432301
    Elkies28.K28Q047.datum079.translatedRoot Elkies28.K28Q047.datum080.translatedRoot Elkies28.K28Q047.datum081.translatedRoot
    Elkies28.K28Q047.datum079.exponent Elkies28.K28Q047.datum080.exponent Elkies28.K28Q047.datum081.exponent
    Elkies28.K28Q047.datum079.root Elkies28.K28Q047.datum080.root Elkies28.K28Q047.datum081.root
    36296 36297 36298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum079 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum079 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum080 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum080 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum081 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum081 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139705) =
      [(36296, 2), (36297, 2), (36298, 2)])

/-- Fully split scalar CSR row 139706, above 432349. -/
theorem row_139706 : ordinaryPi (FullData.A.row (139706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432349) := ⟨Elkies28.K28Q047.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139706 : Fin 149155) 432349
    Elkies28.K28Q047.datum085.translatedRoot Elkies28.K28Q047.datum086.translatedRoot Elkies28.K28Q047.datum087.translatedRoot
    Elkies28.K28Q047.datum085.exponent Elkies28.K28Q047.datum086.exponent Elkies28.K28Q047.datum087.exponent
    Elkies28.K28Q047.datum085.root Elkies28.K28Q047.datum086.root Elkies28.K28Q047.datum087.root
    36302 36303 36304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum085 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum085 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum086 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum086 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum086 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum087 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum087 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum087 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139706) =
      [(36302, 2), (36303, 2), (36304, 2)])

/-- Fully split scalar CSR row 139707, above 432401. -/
theorem row_139707 : ordinaryPi (FullData.A.row (139707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432401) := ⟨Elkies28.K28Q047.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139707 : Fin 149155) 432401
    Elkies28.K28Q047.datum091.translatedRoot Elkies28.K28Q047.datum092.translatedRoot Elkies28.K28Q047.datum093.translatedRoot
    Elkies28.K28Q047.datum091.exponent Elkies28.K28Q047.datum092.exponent Elkies28.K28Q047.datum093.exponent
    Elkies28.K28Q047.datum091.root Elkies28.K28Q047.datum092.root Elkies28.K28Q047.datum093.root
    36308 36309 36310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum091 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum091 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum092 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum092 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum092 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum093 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum093 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139707) =
      [(36308, 2), (36309, 2), (36310, 2)])

/-- Fully split scalar CSR row 139708, above 432433. -/
theorem row_139708 : ordinaryPi (FullData.A.row (139708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432433) := ⟨Elkies28.K28Q047.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139708 : Fin 149155) 432433
    Elkies28.K28Q047.datum095.translatedRoot Elkies28.K28Q047.datum096.translatedRoot Elkies28.K28Q047.datum097.translatedRoot
    Elkies28.K28Q047.datum095.exponent Elkies28.K28Q047.datum096.exponent Elkies28.K28Q047.datum097.exponent
    Elkies28.K28Q047.datum095.root Elkies28.K28Q047.datum096.root Elkies28.K28Q047.datum097.root
    36312 36313 36314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum095 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum095 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum096 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum096 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum097 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum097 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139708) =
      [(36312, 2), (36313, 2), (36314, 2)])

/-- Fully split scalar CSR row 139709, above 432479. -/
theorem row_139709 : ordinaryPi (FullData.A.row (139709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432479) := ⟨Elkies28.K28Q047.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139709 : Fin 149155) 432479
    Elkies28.K28Q047.datum099.translatedRoot Elkies28.K28Q047.datum100.translatedRoot Elkies28.K28Q047.datum101.translatedRoot
    Elkies28.K28Q047.datum099.exponent Elkies28.K28Q047.datum100.exponent Elkies28.K28Q047.datum101.exponent
    Elkies28.K28Q047.datum099.root Elkies28.K28Q047.datum100.root Elkies28.K28Q047.datum101.root
    36316 36317 36318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum099 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum099 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum100 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum100 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum101 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum101 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139709) =
      [(36316, 2), (36317, 2), (36318, 2)])

/-- Fully split scalar CSR row 139710, above 432499. -/
theorem row_139710 : ordinaryPi (FullData.A.row (139710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432499) := ⟨Elkies28.K28Q047.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139710 : Fin 149155) 432499
    Elkies28.K28Q047.datum102.translatedRoot Elkies28.K28Q047.datum103.translatedRoot Elkies28.K28Q047.datum104.translatedRoot
    Elkies28.K28Q047.datum102.exponent Elkies28.K28Q047.datum103.exponent Elkies28.K28Q047.datum104.exponent
    Elkies28.K28Q047.datum102.root Elkies28.K28Q047.datum103.root Elkies28.K28Q047.datum104.root
    36319 36320 36321
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum102 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum102 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum102 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum103 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum103 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum104 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum104 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum104 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36321, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139710) =
      [(36319, 2), (36320, 2), (36321, 2)])

/-- Fully split scalar CSR row 139711, above 432503. -/
theorem row_139711 : ordinaryPi (FullData.A.row (139711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432503) := ⟨Elkies28.K28Q047.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139711 : Fin 149155) 432503
    Elkies28.K28Q047.datum105.translatedRoot Elkies28.K28Q047.datum106.translatedRoot Elkies28.K28Q047.datum107.translatedRoot
    Elkies28.K28Q047.datum105.exponent Elkies28.K28Q047.datum106.exponent Elkies28.K28Q047.datum107.exponent
    Elkies28.K28Q047.datum105.root Elkies28.K28Q047.datum106.root Elkies28.K28Q047.datum107.root
    36322 36323 36324
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum105 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum105 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum105 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum106 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum106 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum106 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum107 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum107 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum107 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36324, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139711) =
      [(36322, 2), (36323, 2), (36324, 2)])

/-- Fully split scalar CSR row 139712, above 432793. -/
theorem row_139712 : ordinaryPi (FullData.A.row (139712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432793) := ⟨Elkies28.K28Q047.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139712 : Fin 149155) 432793
    Elkies28.K28Q047.datum123.translatedRoot Elkies28.K28Q047.datum124.translatedRoot Elkies28.K28Q047.datum125.translatedRoot
    Elkies28.K28Q047.datum123.exponent Elkies28.K28Q047.datum124.exponent Elkies28.K28Q047.datum125.exponent
    Elkies28.K28Q047.datum123.root Elkies28.K28Q047.datum124.root Elkies28.K28Q047.datum125.root
    36340 36341 36342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum123 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum123 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum124 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum124 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum125 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum125 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139712) =
      [(36340, 2), (36341, 2), (36342, 2)])

/-- Fully split scalar CSR row 139713, above 432857. -/
theorem row_139713 : ordinaryPi (FullData.A.row (139713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 432857) := ⟨Elkies28.K28Q047.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139713 : Fin 149155) 432857
    Elkies28.K28Q047.datum127.translatedRoot Elkies28.K28Q047.datum128.translatedRoot Elkies28.K28Q047.datum129.translatedRoot
    Elkies28.K28Q047.datum127.exponent Elkies28.K28Q047.datum128.exponent Elkies28.K28Q047.datum129.exponent
    Elkies28.K28Q047.datum127.root Elkies28.K28Q047.datum128.root Elkies28.K28Q047.datum129.root
    36344 36345 36346
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum127 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum127 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum128 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum128 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum129 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum129 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36346, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139713) =
      [(36344, 2), (36345, 2), (36346, 2)])

/-- Fully split scalar CSR row 139714, above 433051. -/
theorem row_139714 : ordinaryPi (FullData.A.row (139714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433051) := ⟨Elkies28.K28Q047.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139714 : Fin 149155) 433051
    Elkies28.K28Q047.datum133.translatedRoot Elkies28.K28Q047.datum134.translatedRoot Elkies28.K28Q047.datum135.translatedRoot
    Elkies28.K28Q047.datum133.exponent Elkies28.K28Q047.datum134.exponent Elkies28.K28Q047.datum135.exponent
    Elkies28.K28Q047.datum133.root Elkies28.K28Q047.datum134.root Elkies28.K28Q047.datum135.root
    36350 36351 36352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum133 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum133 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum133 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum134 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum134 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum134 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum135 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum135 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139714) =
      [(36350, 2), (36351, 2), (36352, 2)])

/-- Fully split scalar CSR row 139715, above 433267. -/
theorem row_139715 : ordinaryPi (FullData.A.row (139715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433267) := ⟨Elkies28.K28Q047.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139715 : Fin 149155) 433267
    Elkies28.K28Q047.datum146.translatedRoot Elkies28.K28Q047.datum147.translatedRoot Elkies28.K28Q047.datum148.translatedRoot
    Elkies28.K28Q047.datum146.exponent Elkies28.K28Q047.datum147.exponent Elkies28.K28Q047.datum148.exponent
    Elkies28.K28Q047.datum146.root Elkies28.K28Q047.datum147.root Elkies28.K28Q047.datum148.root
    36363 36364 36365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum146 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum146 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum147 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum147 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum148 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum148 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139715) =
      [(36363, 2), (36364, 2), (36365, 2)])

/-- Fully split scalar CSR row 139716, above 433319. -/
theorem row_139716 : ordinaryPi (FullData.A.row (139716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433319) := ⟨Elkies28.K28Q047.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139716 : Fin 149155) 433319
    Elkies28.K28Q047.datum151.translatedRoot Elkies28.K28Q047.datum152.translatedRoot Elkies28.K28Q047.datum153.translatedRoot
    Elkies28.K28Q047.datum151.exponent Elkies28.K28Q047.datum152.exponent Elkies28.K28Q047.datum153.exponent
    Elkies28.K28Q047.datum151.root Elkies28.K28Q047.datum152.root Elkies28.K28Q047.datum153.root
    36368 36369 36370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum151 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum151 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum151 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum152 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum152 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum152 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum153 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum153 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum153 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139716) =
      [(36368, 2), (36369, 2), (36370, 2)])

/-- Fully split scalar CSR row 139717, above 433357. -/
theorem row_139717 : ordinaryPi (FullData.A.row (139717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433357) := ⟨Elkies28.K28Q047.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139717 : Fin 149155) 433357
    Elkies28.K28Q047.datum155.translatedRoot Elkies28.K28Q047.datum156.translatedRoot Elkies28.K28Q047.datum157.translatedRoot
    Elkies28.K28Q047.datum155.exponent Elkies28.K28Q047.datum156.exponent Elkies28.K28Q047.datum157.exponent
    Elkies28.K28Q047.datum155.root Elkies28.K28Q047.datum156.root Elkies28.K28Q047.datum157.root
    36372 36373 36374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum155 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum155 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum156 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum156 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum157 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum157 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum157 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139717) =
      [(36372, 2), (36373, 2), (36374, 2)])

/-- Fully split scalar CSR row 139718, above 433369. -/
theorem row_139718 : ordinaryPi (FullData.A.row (139718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433369) := ⟨Elkies28.K28Q047.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139718 : Fin 149155) 433369
    Elkies28.K28Q047.datum159.translatedRoot Elkies28.K28Q047.datum160.translatedRoot Elkies28.K28Q047.datum161.translatedRoot
    Elkies28.K28Q047.datum159.exponent Elkies28.K28Q047.datum160.exponent Elkies28.K28Q047.datum161.exponent
    Elkies28.K28Q047.datum159.root Elkies28.K28Q047.datum160.root Elkies28.K28Q047.datum161.root
    36376 36377 36378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum159 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum159 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum160 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum160 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum161 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum161 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139718) =
      [(36376, 2), (36377, 2), (36378, 2)])

/-- Fully split scalar CSR row 139719, above 433399. -/
theorem row_139719 : ordinaryPi (FullData.A.row (139719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433399) := ⟨Elkies28.K28Q047.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139719 : Fin 149155) 433399
    Elkies28.K28Q047.datum163.translatedRoot Elkies28.K28Q047.datum164.translatedRoot Elkies28.K28Q047.datum165.translatedRoot
    Elkies28.K28Q047.datum163.exponent Elkies28.K28Q047.datum164.exponent Elkies28.K28Q047.datum165.exponent
    Elkies28.K28Q047.datum163.root Elkies28.K28Q047.datum164.root Elkies28.K28Q047.datum165.root
    36380 36381 36382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum163 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum163 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum164 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum164 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum165 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum165 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139719) =
      [(36380, 2), (36381, 2), (36382, 2)])

/-- Fully split scalar CSR row 139720, above 433453. -/
theorem row_139720 : ordinaryPi (FullData.A.row (139720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433453) := ⟨Elkies28.K28Q047.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139720 : Fin 149155) 433453
    Elkies28.K28Q047.datum168.translatedRoot Elkies28.K28Q047.datum169.translatedRoot Elkies28.K28Q047.datum170.translatedRoot
    Elkies28.K28Q047.datum168.exponent Elkies28.K28Q047.datum169.exponent Elkies28.K28Q047.datum170.exponent
    Elkies28.K28Q047.datum168.root Elkies28.K28Q047.datum169.root Elkies28.K28Q047.datum170.root
    36385 36386 36387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum168 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum168 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum168 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum169 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum169 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum170 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum170 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum170 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139720) =
      [(36385, 2), (36386, 2), (36387, 2)])

/-- Fully split scalar CSR row 139721, above 433627. -/
theorem row_139721 : ordinaryPi (FullData.A.row (139721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433627) := ⟨Elkies28.K28Q047.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139721 : Fin 149155) 433627
    Elkies28.K28Q047.datum177.translatedRoot Elkies28.K28Q047.datum178.translatedRoot Elkies28.K28Q047.datum179.translatedRoot
    Elkies28.K28Q047.datum177.exponent Elkies28.K28Q047.datum178.exponent Elkies28.K28Q047.datum179.exponent
    Elkies28.K28Q047.datum177.root Elkies28.K28Q047.datum178.root Elkies28.K28Q047.datum179.root
    36394 36395 36396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum177 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum177 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum177 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum178 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum178 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum179 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum179 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139721) =
      [(36394, 2), (36395, 2), (36396, 2)])

/-- Fully split scalar CSR row 139722, above 433639. -/
theorem row_139722 : ordinaryPi (FullData.A.row (139722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433639) := ⟨Elkies28.K28Q047.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139722 : Fin 149155) 433639
    Elkies28.K28Q047.datum181.translatedRoot Elkies28.K28Q047.datum182.translatedRoot Elkies28.K28Q047.datum183.translatedRoot
    Elkies28.K28Q047.datum181.exponent Elkies28.K28Q047.datum182.exponent Elkies28.K28Q047.datum183.exponent
    Elkies28.K28Q047.datum181.root Elkies28.K28Q047.datum182.root Elkies28.K28Q047.datum183.root
    36398 36399 36400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum181 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum181 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum182 ∈ Elkies28.K28C181.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum182 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum183 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum183 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139722) =
      [(36398, 2), (36399, 2), (36400, 2)])

/-- Fully split scalar CSR row 139723, above 433787. -/
theorem row_139723 : ordinaryPi (FullData.A.row (139723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433787) := ⟨Elkies28.K28Q047.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139723 : Fin 149155) 433787
    Elkies28.K28Q047.datum193.translatedRoot Elkies28.K28Q047.datum194.translatedRoot Elkies28.K28Q047.datum195.translatedRoot
    Elkies28.K28Q047.datum193.exponent Elkies28.K28Q047.datum194.exponent Elkies28.K28Q047.datum195.exponent
    Elkies28.K28Q047.datum193.root Elkies28.K28Q047.datum194.root Elkies28.K28Q047.datum195.root
    36410 36411 36412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum193 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum193 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum194 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum194 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum195 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum195 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139723) =
      [(36410, 2), (36411, 2), (36412, 2)])

/-- Fully split scalar CSR row 139724, above 433861. -/
theorem row_139724 : ordinaryPi (FullData.A.row (139724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433861) := ⟨Elkies28.K28Q047.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139724 : Fin 149155) 433861
    Elkies28.K28Q047.datum197.translatedRoot Elkies28.K28Q047.datum198.translatedRoot Elkies28.K28Q047.datum199.translatedRoot
    Elkies28.K28Q047.datum197.exponent Elkies28.K28Q047.datum198.exponent Elkies28.K28Q047.datum199.exponent
    Elkies28.K28Q047.datum197.root Elkies28.K28Q047.datum198.root Elkies28.K28Q047.datum199.root
    36414 36415 36416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum197 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum197 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum198 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum198 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum199 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum199 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139724) =
      [(36414, 2), (36415, 2), (36416, 2)])

/-- Fully split scalar CSR row 139725, above 433931. -/
theorem row_139725 : ordinaryPi (FullData.A.row (139725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 433931) := ⟨Elkies28.K28Q047.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139725 : Fin 149155) 433931
    Elkies28.K28Q047.datum203.translatedRoot Elkies28.K28Q047.datum204.translatedRoot Elkies28.K28Q047.datum205.translatedRoot
    Elkies28.K28Q047.datum203.exponent Elkies28.K28Q047.datum204.exponent Elkies28.K28Q047.datum205.exponent
    Elkies28.K28Q047.datum203.root Elkies28.K28Q047.datum204.root Elkies28.K28Q047.datum205.root
    36420 36421 36422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum203 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum203 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum204 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum204 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum205 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum205 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139725) =
      [(36420, 2), (36421, 2), (36422, 2)])

/-- Fully split scalar CSR row 139726, above 434039. -/
theorem row_139726 : ordinaryPi (FullData.A.row (139726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434039) := ⟨Elkies28.K28Q047.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139726 : Fin 149155) 434039
    Elkies28.K28Q047.datum208.translatedRoot Elkies28.K28Q047.datum209.translatedRoot Elkies28.K28Q047.datum210.translatedRoot
    Elkies28.K28Q047.datum208.exponent Elkies28.K28Q047.datum209.exponent Elkies28.K28Q047.datum210.exponent
    Elkies28.K28Q047.datum208.root Elkies28.K28Q047.datum209.root Elkies28.K28Q047.datum210.root
    36425 36426 36427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum208 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum208 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum209 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum209 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum210 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum210 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139726) =
      [(36425, 2), (36426, 2), (36427, 2)])

/-- Fully split scalar CSR row 139727, above 434179. -/
theorem row_139727 : ordinaryPi (FullData.A.row (139727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434179) := ⟨Elkies28.K28Q047.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139727 : Fin 149155) 434179
    Elkies28.K28Q047.datum217.translatedRoot Elkies28.K28Q047.datum218.translatedRoot Elkies28.K28Q047.datum219.translatedRoot
    Elkies28.K28Q047.datum217.exponent Elkies28.K28Q047.datum218.exponent Elkies28.K28Q047.datum219.exponent
    Elkies28.K28Q047.datum217.root Elkies28.K28Q047.datum218.root Elkies28.K28Q047.datum219.root
    36434 36435 36436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum217 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum217 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum218 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum218 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum219 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum219 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139727) =
      [(36434, 2), (36435, 2), (36436, 2)])

/-- Fully split scalar CSR row 139728, above 434191. -/
theorem row_139728 : ordinaryPi (FullData.A.row (139728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434191) := ⟨Elkies28.K28Q047.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139728 : Fin 149155) 434191
    Elkies28.K28Q047.datum220.translatedRoot Elkies28.K28Q047.datum221.translatedRoot Elkies28.K28Q047.datum222.translatedRoot
    Elkies28.K28Q047.datum220.exponent Elkies28.K28Q047.datum221.exponent Elkies28.K28Q047.datum222.exponent
    Elkies28.K28Q047.datum220.root Elkies28.K28Q047.datum221.root Elkies28.K28Q047.datum222.root
    36437 36438 36439
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum220 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum220 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum221 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum221 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum222 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum222 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36439, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139728) =
      [(36437, 2), (36438, 2), (36439, 2)])

/-- Fully split scalar CSR row 139729, above 434209. -/
theorem row_139729 : ordinaryPi (FullData.A.row (139729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434209) := ⟨Elkies28.K28Q047.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139729 : Fin 149155) 434209
    Elkies28.K28Q047.datum224.translatedRoot Elkies28.K28Q047.datum225.translatedRoot Elkies28.K28Q047.datum226.translatedRoot
    Elkies28.K28Q047.datum224.exponent Elkies28.K28Q047.datum225.exponent Elkies28.K28Q047.datum226.exponent
    Elkies28.K28Q047.datum224.root Elkies28.K28Q047.datum225.root Elkies28.K28Q047.datum226.root
    36441 36442 36443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum224 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum224 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum225 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum225 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum226 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum226 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139729) =
      [(36441, 2), (36442, 2), (36443, 2)])

/-- Fully split scalar CSR row 139730, above 434249. -/
theorem row_139730 : ordinaryPi (FullData.A.row (139730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434249) := ⟨Elkies28.K28Q047.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139730 : Fin 149155) 434249
    Elkies28.K28Q047.datum230.translatedRoot Elkies28.K28Q047.datum231.translatedRoot Elkies28.K28Q047.datum232.translatedRoot
    Elkies28.K28Q047.datum230.exponent Elkies28.K28Q047.datum231.exponent Elkies28.K28Q047.datum232.exponent
    Elkies28.K28Q047.datum230.root Elkies28.K28Q047.datum231.root Elkies28.K28Q047.datum232.root
    36447 36448 36449
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum230 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum230 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum231 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum231 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum231 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum232 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum232 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36449, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139730) =
      [(36447, 2), (36448, 2), (36449, 2)])

/-- Fully split scalar CSR row 139731, above 434267. -/
theorem row_139731 : ordinaryPi (FullData.A.row (139731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434267) := ⟨Elkies28.K28Q047.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139731 : Fin 149155) 434267
    Elkies28.K28Q047.datum234.translatedRoot Elkies28.K28Q047.datum235.translatedRoot Elkies28.K28Q047.datum236.translatedRoot
    Elkies28.K28Q047.datum234.exponent Elkies28.K28Q047.datum235.exponent Elkies28.K28Q047.datum236.exponent
    Elkies28.K28Q047.datum234.root Elkies28.K28Q047.datum235.root Elkies28.K28Q047.datum236.root
    36451 36452 36453
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum234 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum234 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum235 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum235 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum236 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum236 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36453, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139731) =
      [(36451, 2), (36452, 2), (36453, 2)])

/-- Fully split scalar CSR row 139732, above 434303. -/
theorem row_139732 : ordinaryPi (FullData.A.row (139732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434303) := ⟨Elkies28.K28Q047.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139732 : Fin 149155) 434303
    Elkies28.K28Q047.datum239.translatedRoot Elkies28.K28Q047.datum240.translatedRoot Elkies28.K28Q047.datum241.translatedRoot
    Elkies28.K28Q047.datum239.exponent Elkies28.K28Q047.datum240.exponent Elkies28.K28Q047.datum241.exponent
    Elkies28.K28Q047.datum239.root Elkies28.K28Q047.datum240.root Elkies28.K28Q047.datum241.root
    36456 36457 36458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum239 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum239 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum239 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum240 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum240 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum240 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum241 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum241 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139732) =
      [(36456, 2), (36457, 2), (36458, 2)])

/-- Fully split scalar CSR row 139733, above 434363. -/
theorem row_139733 : ordinaryPi (FullData.A.row (139733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434363) := ⟨Elkies28.K28Q047.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139733 : Fin 149155) 434363
    Elkies28.K28Q047.datum243.translatedRoot Elkies28.K28Q047.datum244.translatedRoot Elkies28.K28Q047.datum245.translatedRoot
    Elkies28.K28Q047.datum243.exponent Elkies28.K28Q047.datum244.exponent Elkies28.K28Q047.datum245.exponent
    Elkies28.K28Q047.datum243.root Elkies28.K28Q047.datum244.root Elkies28.K28Q047.datum245.root
    36460 36461 36462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum243 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum243 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum244 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum244 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum245 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum245 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139733) =
      [(36460, 2), (36461, 2), (36462, 2)])

/-- Fully split scalar CSR row 139734, above 434461. -/
theorem row_139734 : ordinaryPi (FullData.A.row (139734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434461) := ⟨Elkies28.K28Q047.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139734 : Fin 149155) 434461
    Elkies28.K28Q047.datum253.translatedRoot Elkies28.K28Q047.datum254.translatedRoot Elkies28.K28Q047.datum255.translatedRoot
    Elkies28.K28Q047.datum253.exponent Elkies28.K28Q047.datum254.exponent Elkies28.K28Q047.datum255.exponent
    Elkies28.K28Q047.datum253.root Elkies28.K28Q047.datum254.root Elkies28.K28Q047.datum255.root
    36470 36471 36472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum253 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum253 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum254 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum254 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum255 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum255 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139734) =
      [(36470, 2), (36471, 2), (36472, 2)])

/-- Fully split scalar CSR row 139735, above 434611. -/
theorem row_139735 : ordinaryPi (FullData.A.row (139735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434611) := ⟨Elkies28.K28Q047.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139735 : Fin 149155) 434611
    Elkies28.K28Q047.datum262.translatedRoot Elkies28.K28Q047.datum263.translatedRoot Elkies28.K28Q047.datum264.translatedRoot
    Elkies28.K28Q047.datum262.exponent Elkies28.K28Q047.datum263.exponent Elkies28.K28Q047.datum264.exponent
    Elkies28.K28Q047.datum262.root Elkies28.K28Q047.datum263.root Elkies28.K28Q047.datum264.root
    36479 36480 36481
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum262 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum262 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum262 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum263 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum263 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum263 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum264 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum264 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36481, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139735) =
      [(36479, 2), (36480, 2), (36481, 2)])

/-- Fully split scalar CSR row 139736, above 434849. -/
theorem row_139736 : ordinaryPi (FullData.A.row (139736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434849) := ⟨Elkies28.K28Q047.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139736 : Fin 149155) 434849
    Elkies28.K28Q047.datum278.translatedRoot Elkies28.K28Q047.datum279.translatedRoot Elkies28.K28Q047.datum280.translatedRoot
    Elkies28.K28Q047.datum278.exponent Elkies28.K28Q047.datum279.exponent Elkies28.K28Q047.datum280.exponent
    Elkies28.K28Q047.datum278.root Elkies28.K28Q047.datum279.root Elkies28.K28Q047.datum280.root
    36495 36496 36497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum278 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum278 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum279 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum279 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum280 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum280 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum280 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139736) =
      [(36495, 2), (36496, 2), (36497, 2)])

/-- Fully split scalar CSR row 139737, above 434857. -/
theorem row_139737 : ordinaryPi (FullData.A.row (139737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434857) := ⟨Elkies28.K28Q047.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139737 : Fin 149155) 434857
    Elkies28.K28Q047.datum281.translatedRoot Elkies28.K28Q047.datum282.translatedRoot Elkies28.K28Q047.datum283.translatedRoot
    Elkies28.K28Q047.datum281.exponent Elkies28.K28Q047.datum282.exponent Elkies28.K28Q047.datum283.exponent
    Elkies28.K28Q047.datum281.root Elkies28.K28Q047.datum282.root Elkies28.K28Q047.datum283.root
    36498 36499 36500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum281 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum281 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum282 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum282 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum283 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum283 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139737) =
      [(36498, 2), (36499, 2), (36500, 2)])

/-- Fully split scalar CSR row 139738, above 434909. -/
theorem row_139738 : ordinaryPi (FullData.A.row (139738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434909) := ⟨Elkies28.K28Q047.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139738 : Fin 149155) 434909
    Elkies28.K28Q047.datum285.translatedRoot Elkies28.K28Q047.datum286.translatedRoot Elkies28.K28Q047.datum287.translatedRoot
    Elkies28.K28Q047.datum285.exponent Elkies28.K28Q047.datum286.exponent Elkies28.K28Q047.datum287.exponent
    Elkies28.K28Q047.datum285.root Elkies28.K28Q047.datum286.root Elkies28.K28Q047.datum287.root
    36502 36503 36504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum285 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum285 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum285 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum286 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum286 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum287 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum287 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum287 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139738) =
      [(36502, 2), (36503, 2), (36504, 2)])

/-- Fully split scalar CSR row 139739, above 434923. -/
theorem row_139739 : ordinaryPi (FullData.A.row (139739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434923) := ⟨Elkies28.K28Q047.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139739 : Fin 149155) 434923
    Elkies28.K28Q047.datum288.translatedRoot Elkies28.K28Q047.datum289.translatedRoot Elkies28.K28Q047.datum290.translatedRoot
    Elkies28.K28Q047.datum288.exponent Elkies28.K28Q047.datum289.exponent Elkies28.K28Q047.datum290.exponent
    Elkies28.K28Q047.datum288.root Elkies28.K28Q047.datum289.root Elkies28.K28Q047.datum290.root
    36505 36506 36507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum288 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum288 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum288 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum289 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum289 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum289 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum290 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum290 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum290 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139739) =
      [(36505, 2), (36506, 2), (36507, 2)])

/-- Fully split scalar CSR row 139740, above 434933. -/
theorem row_139740 : ordinaryPi (FullData.A.row (139740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434933) := ⟨Elkies28.K28Q047.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139740 : Fin 149155) 434933
    Elkies28.K28Q047.datum292.translatedRoot Elkies28.K28Q047.datum293.translatedRoot Elkies28.K28Q047.datum294.translatedRoot
    Elkies28.K28Q047.datum292.exponent Elkies28.K28Q047.datum293.exponent Elkies28.K28Q047.datum294.exponent
    Elkies28.K28Q047.datum292.root Elkies28.K28Q047.datum293.root Elkies28.K28Q047.datum294.root
    36509 36510 36511
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum292 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum292 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum293 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum293 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum294 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum294 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36511, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139740) =
      [(36509, 2), (36510, 2), (36511, 2)])

/-- Fully split scalar CSR row 139741, above 434939. -/
theorem row_139741 : ordinaryPi (FullData.A.row (139741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434939) := ⟨Elkies28.K28Q047.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139741 : Fin 149155) 434939
    Elkies28.K28Q047.datum295.translatedRoot Elkies28.K28Q047.datum296.translatedRoot Elkies28.K28Q047.datum297.translatedRoot
    Elkies28.K28Q047.datum295.exponent Elkies28.K28Q047.datum296.exponent Elkies28.K28Q047.datum297.exponent
    Elkies28.K28Q047.datum295.root Elkies28.K28Q047.datum296.root Elkies28.K28Q047.datum297.root
    36512 36513 36514
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum295 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum295 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum295 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum296 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum296 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum296 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum297 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum297 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum297 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36514, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139741) =
      [(36512, 2), (36513, 2), (36514, 2)])

/-- Fully split scalar CSR row 139742, above 434977. -/
theorem row_139742 : ordinaryPi (FullData.A.row (139742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 434977) := ⟨Elkies28.K28Q047.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139742 : Fin 149155) 434977
    Elkies28.K28Q047.datum299.translatedRoot Elkies28.K28Q047.datum300.translatedRoot Elkies28.K28Q047.datum301.translatedRoot
    Elkies28.K28Q047.datum299.exponent Elkies28.K28Q047.datum300.exponent Elkies28.K28Q047.datum301.exponent
    Elkies28.K28Q047.datum299.root Elkies28.K28Q047.datum300.root Elkies28.K28Q047.datum301.root
    36516 36517 36518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum299 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum299 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum299 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum300 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum300 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum300 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum301 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum301 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139742) =
      [(36516, 2), (36517, 2), (36518, 2)])

/-- Fully split scalar CSR row 139743, above 435041. -/
theorem row_139743 : ordinaryPi (FullData.A.row (139743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435041) := ⟨Elkies28.K28Q047.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139743 : Fin 149155) 435041
    Elkies28.K28Q047.datum304.translatedRoot Elkies28.K28Q047.datum305.translatedRoot Elkies28.K28Q047.datum306.translatedRoot
    Elkies28.K28Q047.datum304.exponent Elkies28.K28Q047.datum305.exponent Elkies28.K28Q047.datum306.exponent
    Elkies28.K28Q047.datum304.root Elkies28.K28Q047.datum305.root Elkies28.K28Q047.datum306.root
    36521 36522 36523
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum304 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum304 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum305 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum305 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum306 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum306 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36523, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139743) =
      [(36521, 2), (36522, 2), (36523, 2)])

/-- Fully split scalar CSR row 139744, above 435181. -/
theorem row_139744 : ordinaryPi (FullData.A.row (139744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435181) := ⟨Elkies28.K28Q047.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139744 : Fin 149155) 435181
    Elkies28.K28Q047.datum314.translatedRoot Elkies28.K28Q047.datum315.translatedRoot Elkies28.K28Q047.datum316.translatedRoot
    Elkies28.K28Q047.datum314.exponent Elkies28.K28Q047.datum315.exponent Elkies28.K28Q047.datum316.exponent
    Elkies28.K28Q047.datum314.root Elkies28.K28Q047.datum315.root Elkies28.K28Q047.datum316.root
    36531 36532 36533
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum314 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum314 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum315 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum315 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum316 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum316 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36533, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139744) =
      [(36531, 2), (36532, 2), (36533, 2)])

/-- Fully split scalar CSR row 139745, above 435187. -/
theorem row_139745 : ordinaryPi (FullData.A.row (139745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435187) := ⟨Elkies28.K28Q047.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139745 : Fin 149155) 435187
    Elkies28.K28Q047.datum317.translatedRoot Elkies28.K28Q047.datum318.translatedRoot Elkies28.K28Q047.datum319.translatedRoot
    Elkies28.K28Q047.datum317.exponent Elkies28.K28Q047.datum318.exponent Elkies28.K28Q047.datum319.exponent
    Elkies28.K28Q047.datum317.root Elkies28.K28Q047.datum318.root Elkies28.K28Q047.datum319.root
    36534 36535 36536
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum317 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum317 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum318 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum318 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum319 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum319 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36536, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139745) =
      [(36534, 2), (36535, 2), (36536, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
