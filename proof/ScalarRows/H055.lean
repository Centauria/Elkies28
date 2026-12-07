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
/-- Fully split scalar CSR row 139146, above 391021. -/
theorem row_139146 : ordinaryPi (FullData.A.row (139146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391021) := ⟨Elkies28.K28Q039.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139146 : Fin 149155) 391021
    Elkies28.K28Q039.datum046.translatedRoot Elkies28.K28Q039.datum047.translatedRoot Elkies28.K28Q039.datum048.translatedRoot
    Elkies28.K28Q039.datum046.exponent Elkies28.K28Q039.datum047.exponent Elkies28.K28Q039.datum048.exponent
    Elkies28.K28Q039.datum046.root Elkies28.K28Q039.datum047.root Elkies28.K28Q039.datum048.root
    33063 33064 33065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum046 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum046 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum046 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum047 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum047 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum048 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum048 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139146) =
      [(33063, 2), (33064, 2), (33065, 2)])

/-- Fully split scalar CSR row 139147, above 391049. -/
theorem row_139147 : ordinaryPi (FullData.A.row (139147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391049) := ⟨Elkies28.K28Q039.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139147 : Fin 149155) 391049
    Elkies28.K28Q039.datum050.translatedRoot Elkies28.K28Q039.datum051.translatedRoot Elkies28.K28Q039.datum052.translatedRoot
    Elkies28.K28Q039.datum050.exponent Elkies28.K28Q039.datum051.exponent Elkies28.K28Q039.datum052.exponent
    Elkies28.K28Q039.datum050.root Elkies28.K28Q039.datum051.root Elkies28.K28Q039.datum052.root
    33067 33068 33069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum050 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum050 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum051 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum051 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum052 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum052 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139147) =
      [(33067, 2), (33068, 2), (33069, 2)])

/-- Fully split scalar CSR row 139148, above 391063. -/
theorem row_139148 : ordinaryPi (FullData.A.row (139148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391063) := ⟨Elkies28.K28Q039.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139148 : Fin 149155) 391063
    Elkies28.K28Q039.datum054.translatedRoot Elkies28.K28Q039.datum055.translatedRoot Elkies28.K28Q039.datum056.translatedRoot
    Elkies28.K28Q039.datum054.exponent Elkies28.K28Q039.datum055.exponent Elkies28.K28Q039.datum056.exponent
    Elkies28.K28Q039.datum054.root Elkies28.K28Q039.datum055.root Elkies28.K28Q039.datum056.root
    33071 33072 33073
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum054 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum054 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum055 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum055 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum056 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum056 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33073, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139148) =
      [(33071, 2), (33072, 2), (33073, 2)])

/-- Fully split scalar CSR row 139149, above 391133. -/
theorem row_139149 : ordinaryPi (FullData.A.row (139149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391133) := ⟨Elkies28.K28Q039.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139149 : Fin 149155) 391133
    Elkies28.K28Q039.datum060.translatedRoot Elkies28.K28Q039.datum061.translatedRoot Elkies28.K28Q039.datum062.translatedRoot
    Elkies28.K28Q039.datum060.exponent Elkies28.K28Q039.datum061.exponent Elkies28.K28Q039.datum062.exponent
    Elkies28.K28Q039.datum060.root Elkies28.K28Q039.datum061.root Elkies28.K28Q039.datum062.root
    33077 33078 33079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum060 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum060 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum061 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum061 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum062 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum062 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139149) =
      [(33077, 2), (33078, 2), (33079, 2)])

/-- Fully split scalar CSR row 139150, above 391159. -/
theorem row_139150 : ordinaryPi (FullData.A.row (139150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391159) := ⟨Elkies28.K28Q039.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139150 : Fin 149155) 391159
    Elkies28.K28Q039.datum064.translatedRoot Elkies28.K28Q039.datum065.translatedRoot Elkies28.K28Q039.datum066.translatedRoot
    Elkies28.K28Q039.datum064.exponent Elkies28.K28Q039.datum065.exponent Elkies28.K28Q039.datum066.exponent
    Elkies28.K28Q039.datum064.root Elkies28.K28Q039.datum065.root Elkies28.K28Q039.datum066.root
    33081 33082 33083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum064 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum064 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum065 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum065 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum066 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum066 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139150) =
      [(33081, 2), (33082, 2), (33083, 2)])

/-- Fully split scalar CSR row 139151, above 391177. -/
theorem row_139151 : ordinaryPi (FullData.A.row (139151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391177) := ⟨Elkies28.K28Q039.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139151 : Fin 149155) 391177
    Elkies28.K28Q039.datum068.translatedRoot Elkies28.K28Q039.datum069.translatedRoot Elkies28.K28Q039.datum070.translatedRoot
    Elkies28.K28Q039.datum068.exponent Elkies28.K28Q039.datum069.exponent Elkies28.K28Q039.datum070.exponent
    Elkies28.K28Q039.datum068.root Elkies28.K28Q039.datum069.root Elkies28.K28Q039.datum070.root
    33085 33086 33087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum068 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum068 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum069 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum069 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum070 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum070 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139151) =
      [(33085, 2), (33086, 2), (33087, 2)])

/-- Fully split scalar CSR row 139152, above 391247. -/
theorem row_139152 : ordinaryPi (FullData.A.row (139152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391247) := ⟨Elkies28.K28Q039.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139152 : Fin 149155) 391247
    Elkies28.K28Q039.datum075.translatedRoot Elkies28.K28Q039.datum076.translatedRoot Elkies28.K28Q039.datum077.translatedRoot
    Elkies28.K28Q039.datum075.exponent Elkies28.K28Q039.datum076.exponent Elkies28.K28Q039.datum077.exponent
    Elkies28.K28Q039.datum075.root Elkies28.K28Q039.datum076.root Elkies28.K28Q039.datum077.root
    33092 33093 33094
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum075 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum075 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum076 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum076 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum077 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum077 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33094, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139152) =
      [(33092, 2), (33093, 2), (33094, 2)])

/-- Fully split scalar CSR row 139153, above 391249. -/
theorem row_139153 : ordinaryPi (FullData.A.row (139153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391249) := ⟨Elkies28.K28Q039.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139153 : Fin 149155) 391249
    Elkies28.K28Q039.datum078.translatedRoot Elkies28.K28Q039.datum079.translatedRoot Elkies28.K28Q039.datum080.translatedRoot
    Elkies28.K28Q039.datum078.exponent Elkies28.K28Q039.datum079.exponent Elkies28.K28Q039.datum080.exponent
    Elkies28.K28Q039.datum078.root Elkies28.K28Q039.datum079.root Elkies28.K28Q039.datum080.root
    33095 33096 33097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum078 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum078 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum079 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum079 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum080 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum080 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139153) =
      [(33095, 2), (33096, 2), (33097, 2)])

/-- Fully split scalar CSR row 139154, above 391301. -/
theorem row_139154 : ordinaryPi (FullData.A.row (139154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391301) := ⟨Elkies28.K28Q039.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139154 : Fin 149155) 391301
    Elkies28.K28Q039.datum084.translatedRoot Elkies28.K28Q039.datum085.translatedRoot Elkies28.K28Q039.datum086.translatedRoot
    Elkies28.K28Q039.datum084.exponent Elkies28.K28Q039.datum085.exponent Elkies28.K28Q039.datum086.exponent
    Elkies28.K28Q039.datum084.root Elkies28.K28Q039.datum085.root Elkies28.K28Q039.datum086.root
    33101 33102 33103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum084 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum084 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum085 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum085 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum086 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum086 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum086 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139154) =
      [(33101, 2), (33102, 2), (33103, 2)])

/-- Fully split scalar CSR row 139155, above 391351. -/
theorem row_139155 : ordinaryPi (FullData.A.row (139155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391351) := ⟨Elkies28.K28Q039.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139155 : Fin 149155) 391351
    Elkies28.K28Q039.datum089.translatedRoot Elkies28.K28Q039.datum090.translatedRoot Elkies28.K28Q039.datum091.translatedRoot
    Elkies28.K28Q039.datum089.exponent Elkies28.K28Q039.datum090.exponent Elkies28.K28Q039.datum091.exponent
    Elkies28.K28Q039.datum089.root Elkies28.K28Q039.datum090.root Elkies28.K28Q039.datum091.root
    33106 33107 33108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum089 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum089 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum090 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum090 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum091 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum091 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139155) =
      [(33106, 2), (33107, 2), (33108, 2)])

/-- Fully split scalar CSR row 139156, above 391373. -/
theorem row_139156 : ordinaryPi (FullData.A.row (139156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391373) := ⟨Elkies28.K28Q039.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139156 : Fin 149155) 391373
    Elkies28.K28Q039.datum093.translatedRoot Elkies28.K28Q039.datum094.translatedRoot Elkies28.K28Q039.datum095.translatedRoot
    Elkies28.K28Q039.datum093.exponent Elkies28.K28Q039.datum094.exponent Elkies28.K28Q039.datum095.exponent
    Elkies28.K28Q039.datum093.root Elkies28.K28Q039.datum094.root Elkies28.K28Q039.datum095.root
    33110 33111 33112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum093 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum093 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum094 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum094 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum095 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum095 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139156) =
      [(33110, 2), (33111, 2), (33112, 2)])

/-- Fully split scalar CSR row 139157, above 391487. -/
theorem row_139157 : ordinaryPi (FullData.A.row (139157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391487) := ⟨Elkies28.K28Q039.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139157 : Fin 149155) 391487
    Elkies28.K28Q039.datum101.translatedRoot Elkies28.K28Q039.datum102.translatedRoot Elkies28.K28Q039.datum103.translatedRoot
    Elkies28.K28Q039.datum101.exponent Elkies28.K28Q039.datum102.exponent Elkies28.K28Q039.datum103.exponent
    Elkies28.K28Q039.datum101.root Elkies28.K28Q039.datum102.root Elkies28.K28Q039.datum103.root
    33118 33119 33120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum101 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum101 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum102 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum102 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum102 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum103 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum103 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139157) =
      [(33118, 2), (33119, 2), (33120, 2)])

/-- Fully split scalar CSR row 139158, above 391691. -/
theorem row_139158 : ordinaryPi (FullData.A.row (139158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391691) := ⟨Elkies28.K28Q039.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139158 : Fin 149155) 391691
    Elkies28.K28Q039.datum110.translatedRoot Elkies28.K28Q039.datum111.translatedRoot Elkies28.K28Q039.datum112.translatedRoot
    Elkies28.K28Q039.datum110.exponent Elkies28.K28Q039.datum111.exponent Elkies28.K28Q039.datum112.exponent
    Elkies28.K28Q039.datum110.root Elkies28.K28Q039.datum111.root Elkies28.K28Q039.datum112.root
    33127 33128 33129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum110 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum110 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum111 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum111 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum112 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum112 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139158) =
      [(33127, 2), (33128, 2), (33129, 2)])

/-- Fully split scalar CSR row 139159, above 391753. -/
theorem row_139159 : ordinaryPi (FullData.A.row (139159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391753) := ⟨Elkies28.K28Q039.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139159 : Fin 149155) 391753
    Elkies28.K28Q039.datum115.translatedRoot Elkies28.K28Q039.datum116.translatedRoot Elkies28.K28Q039.datum117.translatedRoot
    Elkies28.K28Q039.datum115.exponent Elkies28.K28Q039.datum116.exponent Elkies28.K28Q039.datum117.exponent
    Elkies28.K28Q039.datum115.root Elkies28.K28Q039.datum116.root Elkies28.K28Q039.datum117.root
    33132 33133 33134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum115 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum115 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum116 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum116 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum117 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum117 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum117 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139159) =
      [(33132, 2), (33133, 2), (33134, 2)])

/-- Fully split scalar CSR row 139160, above 391861. -/
theorem row_139160 : ordinaryPi (FullData.A.row (139160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391861) := ⟨Elkies28.K28Q039.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139160 : Fin 149155) 391861
    Elkies28.K28Q039.datum122.translatedRoot Elkies28.K28Q039.datum123.translatedRoot Elkies28.K28Q039.datum124.translatedRoot
    Elkies28.K28Q039.datum122.exponent Elkies28.K28Q039.datum123.exponent Elkies28.K28Q039.datum124.exponent
    Elkies28.K28Q039.datum122.root Elkies28.K28Q039.datum123.root Elkies28.K28Q039.datum124.root
    33139 33140 33141
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum122 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum122 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum123 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum123 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum124 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum124 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33141, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139160) =
      [(33139, 2), (33140, 2), (33141, 2)])

/-- Fully split scalar CSR row 139161, above 391903. -/
theorem row_139161 : ordinaryPi (FullData.A.row (139161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 391903) := ⟨Elkies28.K28Q039.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139161 : Fin 149155) 391903
    Elkies28.K28Q039.datum129.translatedRoot Elkies28.K28Q039.datum130.translatedRoot Elkies28.K28Q039.datum131.translatedRoot
    Elkies28.K28Q039.datum129.exponent Elkies28.K28Q039.datum130.exponent Elkies28.K28Q039.datum131.exponent
    Elkies28.K28Q039.datum129.root Elkies28.K28Q039.datum130.root Elkies28.K28Q039.datum131.root
    33146 33147 33148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum129 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum129 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum130 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum130 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum130 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum131 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum131 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum131 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139161) =
      [(33146, 2), (33147, 2), (33148, 2)])

/-- Fully split scalar CSR row 139162, above 392053. -/
theorem row_139162 : ordinaryPi (FullData.A.row (139162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392053) := ⟨Elkies28.K28Q039.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139162 : Fin 149155) 392053
    Elkies28.K28Q039.datum136.translatedRoot Elkies28.K28Q039.datum137.translatedRoot Elkies28.K28Q039.datum138.translatedRoot
    Elkies28.K28Q039.datum136.exponent Elkies28.K28Q039.datum137.exponent Elkies28.K28Q039.datum138.exponent
    Elkies28.K28Q039.datum136.root Elkies28.K28Q039.datum137.root Elkies28.K28Q039.datum138.root
    33153 33154 33155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum136 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum136 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum137 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum137 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum138 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum138 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139162) =
      [(33153, 2), (33154, 2), (33155, 2)])

/-- Fully split scalar CSR row 139163, above 392087. -/
theorem row_139163 : ordinaryPi (FullData.A.row (139163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392087) := ⟨Elkies28.K28Q039.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139163 : Fin 149155) 392087
    Elkies28.K28Q039.datum140.translatedRoot Elkies28.K28Q039.datum141.translatedRoot Elkies28.K28Q039.datum142.translatedRoot
    Elkies28.K28Q039.datum140.exponent Elkies28.K28Q039.datum141.exponent Elkies28.K28Q039.datum142.exponent
    Elkies28.K28Q039.datum140.root Elkies28.K28Q039.datum141.root Elkies28.K28Q039.datum142.root
    33157 33158 33159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum140 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum140 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum141 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum141 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum142 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum142 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139163) =
      [(33157, 2), (33158, 2), (33159, 2)])

/-- Fully split scalar CSR row 139164, above 392111. -/
theorem row_139164 : ordinaryPi (FullData.A.row (139164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392111) := ⟨Elkies28.K28Q039.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139164 : Fin 149155) 392111
    Elkies28.K28Q039.datum144.translatedRoot Elkies28.K28Q039.datum145.translatedRoot Elkies28.K28Q039.datum146.translatedRoot
    Elkies28.K28Q039.datum144.exponent Elkies28.K28Q039.datum145.exponent Elkies28.K28Q039.datum146.exponent
    Elkies28.K28Q039.datum144.root Elkies28.K28Q039.datum145.root Elkies28.K28Q039.datum146.root
    33161 33162 33163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum144 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum144 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum144 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum145 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum145 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum146 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum146 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139164) =
      [(33161, 2), (33162, 2), (33163, 2)])

/-- Fully split scalar CSR row 139165, above 392213. -/
theorem row_139165 : ordinaryPi (FullData.A.row (139165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392213) := ⟨Elkies28.K28Q039.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139165 : Fin 149155) 392213
    Elkies28.K28Q039.datum150.translatedRoot Elkies28.K28Q039.datum151.translatedRoot Elkies28.K28Q039.datum152.translatedRoot
    Elkies28.K28Q039.datum150.exponent Elkies28.K28Q039.datum151.exponent Elkies28.K28Q039.datum152.exponent
    Elkies28.K28Q039.datum150.root Elkies28.K28Q039.datum151.root Elkies28.K28Q039.datum152.root
    33167 33168 33169
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum150 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum150 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum151 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum151 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum151 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum152 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum152 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum152 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33169, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139165) =
      [(33167, 2), (33168, 2), (33169, 2)])

/-- Fully split scalar CSR row 139166, above 392299. -/
theorem row_139166 : ordinaryPi (FullData.A.row (139166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392299) := ⟨Elkies28.K28Q039.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139166 : Fin 149155) 392299
    Elkies28.K28Q039.datum159.translatedRoot Elkies28.K28Q039.datum160.translatedRoot Elkies28.K28Q039.datum161.translatedRoot
    Elkies28.K28Q039.datum159.exponent Elkies28.K28Q039.datum160.exponent Elkies28.K28Q039.datum161.exponent
    Elkies28.K28Q039.datum159.root Elkies28.K28Q039.datum160.root Elkies28.K28Q039.datum161.root
    33176 33177 33178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum159 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum159 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum160 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum160 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum161 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum161 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139166) =
      [(33176, 2), (33177, 2), (33178, 2)])

/-- Fully split scalar CSR row 139167, above 392333. -/
theorem row_139167 : ordinaryPi (FullData.A.row (139167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392333) := ⟨Elkies28.K28Q039.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139167 : Fin 149155) 392333
    Elkies28.K28Q039.datum162.translatedRoot Elkies28.K28Q039.datum163.translatedRoot Elkies28.K28Q039.datum164.translatedRoot
    Elkies28.K28Q039.datum162.exponent Elkies28.K28Q039.datum163.exponent Elkies28.K28Q039.datum164.exponent
    Elkies28.K28Q039.datum162.root Elkies28.K28Q039.datum163.root Elkies28.K28Q039.datum164.root
    33179 33180 33181
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum162 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum162 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum162 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum163 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum163 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum164 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum164 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33181, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139167) =
      [(33179, 2), (33180, 2), (33181, 2)])

/-- Fully split scalar CSR row 139168, above 392543. -/
theorem row_139168 : ordinaryPi (FullData.A.row (139168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392543) := ⟨Elkies28.K28Q039.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139168 : Fin 149155) 392543
    Elkies28.K28Q039.datum174.translatedRoot Elkies28.K28Q039.datum175.translatedRoot Elkies28.K28Q039.datum176.translatedRoot
    Elkies28.K28Q039.datum174.exponent Elkies28.K28Q039.datum175.exponent Elkies28.K28Q039.datum176.exponent
    Elkies28.K28Q039.datum174.root Elkies28.K28Q039.datum175.root Elkies28.K28Q039.datum176.root
    33191 33192 33193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum174 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum174 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum175 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum175 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum176 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum176 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139168) =
      [(33191, 2), (33192, 2), (33193, 2)])

/-- Fully split scalar CSR row 139169, above 392593. -/
theorem row_139169 : ordinaryPi (FullData.A.row (139169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392593) := ⟨Elkies28.K28Q039.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139169 : Fin 149155) 392593
    Elkies28.K28Q039.datum178.translatedRoot Elkies28.K28Q039.datum179.translatedRoot Elkies28.K28Q039.datum180.translatedRoot
    Elkies28.K28Q039.datum178.exponent Elkies28.K28Q039.datum179.exponent Elkies28.K28Q039.datum180.exponent
    Elkies28.K28Q039.datum178.root Elkies28.K28Q039.datum179.root Elkies28.K28Q039.datum180.root
    33195 33196 33197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum178 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum178 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum179 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum179 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum180 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum180 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139169) =
      [(33195, 2), (33196, 2), (33197, 2)])

/-- Fully split scalar CSR row 139170, above 392611. -/
theorem row_139170 : ordinaryPi (FullData.A.row (139170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392611) := ⟨Elkies28.K28Q039.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139170 : Fin 149155) 392611
    Elkies28.K28Q039.datum181.translatedRoot Elkies28.K28Q039.datum182.translatedRoot Elkies28.K28Q039.datum183.translatedRoot
    Elkies28.K28Q039.datum181.exponent Elkies28.K28Q039.datum182.exponent Elkies28.K28Q039.datum183.exponent
    Elkies28.K28Q039.datum181.root Elkies28.K28Q039.datum182.root Elkies28.K28Q039.datum183.root
    33198 33199 33200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum181 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum181 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum182 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum182 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum183 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum183 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139170) =
      [(33198, 2), (33199, 2), (33200, 2)])

/-- Fully split scalar CSR row 139171, above 392647. -/
theorem row_139171 : ordinaryPi (FullData.A.row (139171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392647) := ⟨Elkies28.K28Q039.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139171 : Fin 149155) 392647
    Elkies28.K28Q039.datum185.translatedRoot Elkies28.K28Q039.datum186.translatedRoot Elkies28.K28Q039.datum187.translatedRoot
    Elkies28.K28Q039.datum185.exponent Elkies28.K28Q039.datum186.exponent Elkies28.K28Q039.datum187.exponent
    Elkies28.K28Q039.datum185.root Elkies28.K28Q039.datum186.root Elkies28.K28Q039.datum187.root
    33202 33203 33204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum185 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum185 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum185 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum186 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum186 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum186 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum187 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum187 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum187 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139171) =
      [(33202, 2), (33203, 2), (33204, 2)])

/-- Fully split scalar CSR row 139172, above 392699. -/
theorem row_139172 : ordinaryPi (FullData.A.row (139172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392699) := ⟨Elkies28.K28Q039.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139172 : Fin 149155) 392699
    Elkies28.K28Q039.datum188.translatedRoot Elkies28.K28Q039.datum189.translatedRoot Elkies28.K28Q039.datum190.translatedRoot
    Elkies28.K28Q039.datum188.exponent Elkies28.K28Q039.datum189.exponent Elkies28.K28Q039.datum190.exponent
    Elkies28.K28Q039.datum188.root Elkies28.K28Q039.datum189.root Elkies28.K28Q039.datum190.root
    33205 33206 33207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum188 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum188 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum188 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum189 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum189 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum190 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum190 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139172) =
      [(33205, 2), (33206, 2), (33207, 2)])

/-- Fully split scalar CSR row 139173, above 392741. -/
theorem row_139173 : ordinaryPi (FullData.A.row (139173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392741) := ⟨Elkies28.K28Q039.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139173 : Fin 149155) 392741
    Elkies28.K28Q039.datum192.translatedRoot Elkies28.K28Q039.datum193.translatedRoot Elkies28.K28Q039.datum194.translatedRoot
    Elkies28.K28Q039.datum192.exponent Elkies28.K28Q039.datum193.exponent Elkies28.K28Q039.datum194.exponent
    Elkies28.K28Q039.datum192.root Elkies28.K28Q039.datum193.root Elkies28.K28Q039.datum194.root
    33209 33210 33211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum192 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum192 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum193 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum193 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum194 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum194 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139173) =
      [(33209, 2), (33210, 2), (33211, 2)])

/-- Fully split scalar CSR row 139174, above 392761. -/
theorem row_139174 : ordinaryPi (FullData.A.row (139174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392761) := ⟨Elkies28.K28Q039.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139174 : Fin 149155) 392761
    Elkies28.K28Q039.datum195.translatedRoot Elkies28.K28Q039.datum196.translatedRoot Elkies28.K28Q039.datum197.translatedRoot
    Elkies28.K28Q039.datum195.exponent Elkies28.K28Q039.datum196.exponent Elkies28.K28Q039.datum197.exponent
    Elkies28.K28Q039.datum195.root Elkies28.K28Q039.datum196.root Elkies28.K28Q039.datum197.root
    33212 33213 33214
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum195 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum195 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum196 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum196 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum197 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum197 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33214, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139174) =
      [(33212, 2), (33213, 2), (33214, 2)])

/-- Fully split scalar CSR row 139175, above 392831. -/
theorem row_139175 : ordinaryPi (FullData.A.row (139175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392831) := ⟨Elkies28.K28Q039.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139175 : Fin 149155) 392831
    Elkies28.K28Q039.datum200.translatedRoot Elkies28.K28Q039.datum201.translatedRoot Elkies28.K28Q039.datum202.translatedRoot
    Elkies28.K28Q039.datum200.exponent Elkies28.K28Q039.datum201.exponent Elkies28.K28Q039.datum202.exponent
    Elkies28.K28Q039.datum200.root Elkies28.K28Q039.datum201.root Elkies28.K28Q039.datum202.root
    33217 33218 33219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum200 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum200 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum201 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum201 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum202 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum202 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139175) =
      [(33217, 2), (33218, 2), (33219, 2)])

/-- Fully split scalar CSR row 139176, above 392857. -/
theorem row_139176 : ordinaryPi (FullData.A.row (139176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392857) := ⟨Elkies28.K28Q039.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139176 : Fin 149155) 392857
    Elkies28.K28Q039.datum204.translatedRoot Elkies28.K28Q039.datum205.translatedRoot Elkies28.K28Q039.datum206.translatedRoot
    Elkies28.K28Q039.datum204.exponent Elkies28.K28Q039.datum205.exponent Elkies28.K28Q039.datum206.exponent
    Elkies28.K28Q039.datum204.root Elkies28.K28Q039.datum205.root Elkies28.K28Q039.datum206.root
    33221 33222 33223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum204 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum204 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum205 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum205 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum206 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum206 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139176) =
      [(33221, 2), (33222, 2), (33223, 2)])

/-- Fully split scalar CSR row 139177, above 392923. -/
theorem row_139177 : ordinaryPi (FullData.A.row (139177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 392923) := ⟨Elkies28.K28Q039.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139177 : Fin 149155) 392923
    Elkies28.K28Q039.datum209.translatedRoot Elkies28.K28Q039.datum210.translatedRoot Elkies28.K28Q039.datum211.translatedRoot
    Elkies28.K28Q039.datum209.exponent Elkies28.K28Q039.datum210.exponent Elkies28.K28Q039.datum211.exponent
    Elkies28.K28Q039.datum209.root Elkies28.K28Q039.datum210.root Elkies28.K28Q039.datum211.root
    33226 33227 33228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum209 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum209 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum210 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum210 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum211 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum211 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139177) =
      [(33226, 2), (33227, 2), (33228, 2)])

/-- Fully split scalar CSR row 139178, above 393007. -/
theorem row_139178 : ordinaryPi (FullData.A.row (139178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393007) := ⟨Elkies28.K28Q039.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139178 : Fin 149155) 393007
    Elkies28.K28Q039.datum216.translatedRoot Elkies28.K28Q039.datum217.translatedRoot Elkies28.K28Q039.datum218.translatedRoot
    Elkies28.K28Q039.datum216.exponent Elkies28.K28Q039.datum217.exponent Elkies28.K28Q039.datum218.exponent
    Elkies28.K28Q039.datum216.root Elkies28.K28Q039.datum217.root Elkies28.K28Q039.datum218.root
    33233 33234 33235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum216 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum216 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum217 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum217 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum218 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum218 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139178) =
      [(33233, 2), (33234, 2), (33235, 2)])

/-- Fully split scalar CSR row 139179, above 393073. -/
theorem row_139179 : ordinaryPi (FullData.A.row (139179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393073) := ⟨Elkies28.K28Q039.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139179 : Fin 149155) 393073
    Elkies28.K28Q039.datum220.translatedRoot Elkies28.K28Q039.datum221.translatedRoot Elkies28.K28Q039.datum222.translatedRoot
    Elkies28.K28Q039.datum220.exponent Elkies28.K28Q039.datum221.exponent Elkies28.K28Q039.datum222.exponent
    Elkies28.K28Q039.datum220.root Elkies28.K28Q039.datum221.root Elkies28.K28Q039.datum222.root
    33237 33238 33239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum220 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum220 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum221 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum221 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum222 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum222 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139179) =
      [(33237, 2), (33238, 2), (33239, 2)])

/-- Fully split scalar CSR row 139180, above 393077. -/
theorem row_139180 : ordinaryPi (FullData.A.row (139180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393077) := ⟨Elkies28.K28Q039.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139180 : Fin 149155) 393077
    Elkies28.K28Q039.datum223.translatedRoot Elkies28.K28Q039.datum224.translatedRoot Elkies28.K28Q039.datum225.translatedRoot
    Elkies28.K28Q039.datum223.exponent Elkies28.K28Q039.datum224.exponent Elkies28.K28Q039.datum225.exponent
    Elkies28.K28Q039.datum223.root Elkies28.K28Q039.datum224.root Elkies28.K28Q039.datum225.root
    33240 33241 33242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum223 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum223 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum224 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum224 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum225 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum225 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139180) =
      [(33240, 2), (33241, 2), (33242, 2)])

/-- Fully split scalar CSR row 139181, above 393083. -/
theorem row_139181 : ordinaryPi (FullData.A.row (139181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393083) := ⟨Elkies28.K28Q039.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139181 : Fin 149155) 393083
    Elkies28.K28Q039.datum226.translatedRoot Elkies28.K28Q039.datum227.translatedRoot Elkies28.K28Q039.datum228.translatedRoot
    Elkies28.K28Q039.datum226.exponent Elkies28.K28Q039.datum227.exponent Elkies28.K28Q039.datum228.exponent
    Elkies28.K28Q039.datum226.root Elkies28.K28Q039.datum227.root Elkies28.K28Q039.datum228.root
    33243 33244 33245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum226 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum226 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum227 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum227 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum228 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum228 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139181) =
      [(33243, 2), (33244, 2), (33245, 2)])

/-- Fully split scalar CSR row 139182, above 393191. -/
theorem row_139182 : ordinaryPi (FullData.A.row (139182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393191) := ⟨Elkies28.K28Q039.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139182 : Fin 149155) 393191
    Elkies28.K28Q039.datum235.translatedRoot Elkies28.K28Q039.datum236.translatedRoot Elkies28.K28Q039.datum237.translatedRoot
    Elkies28.K28Q039.datum235.exponent Elkies28.K28Q039.datum236.exponent Elkies28.K28Q039.datum237.exponent
    Elkies28.K28Q039.datum235.root Elkies28.K28Q039.datum236.root Elkies28.K28Q039.datum237.root
    33252 33253 33254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum235 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum235 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum236 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum236 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum237 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum237 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139182) =
      [(33252, 2), (33253, 2), (33254, 2)])

/-- Fully split scalar CSR row 139183, above 393203. -/
theorem row_139183 : ordinaryPi (FullData.A.row (139183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393203) := ⟨Elkies28.K28Q039.datum238.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139183 : Fin 149155) 393203
    Elkies28.K28Q039.datum238.translatedRoot Elkies28.K28Q039.datum239.translatedRoot Elkies28.K28Q039.datum240.translatedRoot
    Elkies28.K28Q039.datum238.exponent Elkies28.K28Q039.datum239.exponent Elkies28.K28Q039.datum240.exponent
    Elkies28.K28Q039.datum238.root Elkies28.K28Q039.datum239.root Elkies28.K28Q039.datum240.root
    33255 33256 33257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum238 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum238 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum238 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum239 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum239 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum239 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum240 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum240 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum240 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139183) =
      [(33255, 2), (33256, 2), (33257, 2)])

/-- Fully split scalar CSR row 139184, above 393209. -/
theorem row_139184 : ordinaryPi (FullData.A.row (139184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393209) := ⟨Elkies28.K28Q039.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139184 : Fin 149155) 393209
    Elkies28.K28Q039.datum241.translatedRoot Elkies28.K28Q039.datum242.translatedRoot Elkies28.K28Q039.datum243.translatedRoot
    Elkies28.K28Q039.datum241.exponent Elkies28.K28Q039.datum242.exponent Elkies28.K28Q039.datum243.exponent
    Elkies28.K28Q039.datum241.root Elkies28.K28Q039.datum242.root Elkies28.K28Q039.datum243.root
    33258 33259 33260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum241 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum241 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum242 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum242 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum243 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum243 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139184) =
      [(33258, 2), (33259, 2), (33260, 2)])

/-- Fully split scalar CSR row 139185, above 393257. -/
theorem row_139185 : ordinaryPi (FullData.A.row (139185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393257) := ⟨Elkies28.K28Q039.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139185 : Fin 149155) 393257
    Elkies28.K28Q039.datum245.translatedRoot Elkies28.K28Q039.datum246.translatedRoot Elkies28.K28Q039.datum247.translatedRoot
    Elkies28.K28Q039.datum245.exponent Elkies28.K28Q039.datum246.exponent Elkies28.K28Q039.datum247.exponent
    Elkies28.K28Q039.datum245.root Elkies28.K28Q039.datum246.root Elkies28.K28Q039.datum247.root
    33262 33263 33264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum245 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum245 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum246 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum246 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum247 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum247 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum247 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139185) =
      [(33262, 2), (33263, 2), (33264, 2)])

/-- Fully split scalar CSR row 139186, above 393287. -/
theorem row_139186 : ordinaryPi (FullData.A.row (139186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393287) := ⟨Elkies28.K28Q039.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139186 : Fin 149155) 393287
    Elkies28.K28Q039.datum248.translatedRoot Elkies28.K28Q039.datum249.translatedRoot Elkies28.K28Q039.datum250.translatedRoot
    Elkies28.K28Q039.datum248.exponent Elkies28.K28Q039.datum249.exponent Elkies28.K28Q039.datum250.exponent
    Elkies28.K28Q039.datum248.root Elkies28.K28Q039.datum249.root Elkies28.K28Q039.datum250.root
    33265 33266 33267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum248 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum248 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum248 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum249 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum249 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum250 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum250 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139186) =
      [(33265, 2), (33266, 2), (33267, 2)])

/-- Fully split scalar CSR row 139187, above 393383. -/
theorem row_139187 : ordinaryPi (FullData.A.row (139187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393383) := ⟨Elkies28.K28Q039.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139187 : Fin 149155) 393383
    Elkies28.K28Q039.datum253.translatedRoot Elkies28.K28Q039.datum254.translatedRoot Elkies28.K28Q039.datum255.translatedRoot
    Elkies28.K28Q039.datum253.exponent Elkies28.K28Q039.datum254.exponent Elkies28.K28Q039.datum255.exponent
    Elkies28.K28Q039.datum253.root Elkies28.K28Q039.datum254.root Elkies28.K28Q039.datum255.root
    33270 33271 33272
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum253 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum253 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum254 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum254 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum255 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum255 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33272, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139187) =
      [(33270, 2), (33271, 2), (33272, 2)])

/-- Fully split scalar CSR row 139188, above 393413. -/
theorem row_139188 : ordinaryPi (FullData.A.row (139188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393413) := ⟨Elkies28.K28Q039.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139188 : Fin 149155) 393413
    Elkies28.K28Q039.datum258.translatedRoot Elkies28.K28Q039.datum259.translatedRoot Elkies28.K28Q039.datum260.translatedRoot
    Elkies28.K28Q039.datum258.exponent Elkies28.K28Q039.datum259.exponent Elkies28.K28Q039.datum260.exponent
    Elkies28.K28Q039.datum258.root Elkies28.K28Q039.datum259.root Elkies28.K28Q039.datum260.root
    33275 33276 33277
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum258 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum258 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum259 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum259 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum260 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum260 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33277, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139188) =
      [(33275, 2), (33276, 2), (33277, 2)])

/-- Fully split scalar CSR row 139189, above 393521. -/
theorem row_139189 : ordinaryPi (FullData.A.row (139189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393521) := ⟨Elkies28.K28Q039.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139189 : Fin 149155) 393521
    Elkies28.K28Q039.datum263.translatedRoot Elkies28.K28Q039.datum264.translatedRoot Elkies28.K28Q039.datum265.translatedRoot
    Elkies28.K28Q039.datum263.exponent Elkies28.K28Q039.datum264.exponent Elkies28.K28Q039.datum265.exponent
    Elkies28.K28Q039.datum263.root Elkies28.K28Q039.datum264.root Elkies28.K28Q039.datum265.root
    33280 33281 33282
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum263 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum263 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum263 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum264 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum264 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum265 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum265 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33282, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139189) =
      [(33280, 2), (33281, 2), (33282, 2)])

/-- Fully split scalar CSR row 139190, above 393539. -/
theorem row_139190 : ordinaryPi (FullData.A.row (139190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393539) := ⟨Elkies28.K28Q039.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139190 : Fin 149155) 393539
    Elkies28.K28Q039.datum266.translatedRoot Elkies28.K28Q039.datum267.translatedRoot Elkies28.K28Q039.datum268.translatedRoot
    Elkies28.K28Q039.datum266.exponent Elkies28.K28Q039.datum267.exponent Elkies28.K28Q039.datum268.exponent
    Elkies28.K28Q039.datum266.root Elkies28.K28Q039.datum267.root Elkies28.K28Q039.datum268.root
    33283 33284 33285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum266 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum266 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum267 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum267 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum268 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum268 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139190) =
      [(33283, 2), (33284, 2), (33285, 2)])

/-- Fully split scalar CSR row 139191, above 393541. -/
theorem row_139191 : ordinaryPi (FullData.A.row (139191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393541) := ⟨Elkies28.K28Q039.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139191 : Fin 149155) 393541
    Elkies28.K28Q039.datum269.translatedRoot Elkies28.K28Q039.datum270.translatedRoot Elkies28.K28Q039.datum271.translatedRoot
    Elkies28.K28Q039.datum269.exponent Elkies28.K28Q039.datum270.exponent Elkies28.K28Q039.datum271.exponent
    Elkies28.K28Q039.datum269.root Elkies28.K28Q039.datum270.root Elkies28.K28Q039.datum271.root
    33286 33287 33288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum269 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum269 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum270 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum270 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum271 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum271 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139191) =
      [(33286, 2), (33287, 2), (33288, 2)])

/-- Fully split scalar CSR row 139192, above 393667. -/
theorem row_139192 : ordinaryPi (FullData.A.row (139192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393667) := ⟨Elkies28.K28Q039.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139192 : Fin 149155) 393667
    Elkies28.K28Q039.datum281.translatedRoot Elkies28.K28Q039.datum282.translatedRoot Elkies28.K28Q039.datum283.translatedRoot
    Elkies28.K28Q039.datum281.exponent Elkies28.K28Q039.datum282.exponent Elkies28.K28Q039.datum283.exponent
    Elkies28.K28Q039.datum281.root Elkies28.K28Q039.datum282.root Elkies28.K28Q039.datum283.root
    33298 33299 33300
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum281 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum281 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum282 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum282 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum283 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum283 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33300, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139192) =
      [(33298, 2), (33299, 2), (33300, 2)])

/-- Fully split scalar CSR row 139193, above 393671. -/
theorem row_139193 : ordinaryPi (FullData.A.row (139193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 393671) := ⟨Elkies28.K28Q039.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139193 : Fin 149155) 393671
    Elkies28.K28Q039.datum284.translatedRoot Elkies28.K28Q039.datum285.translatedRoot Elkies28.K28Q039.datum286.translatedRoot
    Elkies28.K28Q039.datum284.exponent Elkies28.K28Q039.datum285.exponent Elkies28.K28Q039.datum286.exponent
    Elkies28.K28Q039.datum284.root Elkies28.K28Q039.datum285.root Elkies28.K28Q039.datum286.root
    33301 33302 33303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum284 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum284 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum285 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum285 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum285 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum286 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum286 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139193) =
      [(33301, 2), (33302, 2), (33303, 2)])

/-- Fully split scalar CSR row 139194, above 394049. -/
theorem row_139194 : ordinaryPi (FullData.A.row (139194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 394049) := ⟨Elkies28.K28Q039.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139194 : Fin 149155) 394049
    Elkies28.K28Q039.datum303.translatedRoot Elkies28.K28Q039.datum304.translatedRoot Elkies28.K28Q039.datum305.translatedRoot
    Elkies28.K28Q039.datum303.exponent Elkies28.K28Q039.datum304.exponent Elkies28.K28Q039.datum305.exponent
    Elkies28.K28Q039.datum303.root Elkies28.K28Q039.datum304.root Elkies28.K28Q039.datum305.root
    33320 33321 33322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum303 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum303 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum304 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum304 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum305 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum305 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139194) =
      [(33320, 2), (33321, 2), (33322, 2)])

/-- Fully split scalar CSR row 139195, above 394123. -/
theorem row_139195 : ordinaryPi (FullData.A.row (139195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 394123) := ⟨Elkies28.K28Q039.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139195 : Fin 149155) 394123
    Elkies28.K28Q039.datum309.translatedRoot Elkies28.K28Q039.datum310.translatedRoot Elkies28.K28Q039.datum311.translatedRoot
    Elkies28.K28Q039.datum309.exponent Elkies28.K28Q039.datum310.exponent Elkies28.K28Q039.datum311.exponent
    Elkies28.K28Q039.datum309.root Elkies28.K28Q039.datum310.root Elkies28.K28Q039.datum311.root
    33326 33327 33328
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum309 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum309 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum310 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum310 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum311 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum311 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum311 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33328, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139195) =
      [(33326, 2), (33327, 2), (33328, 2)])

/-- Fully split scalar CSR row 139196, above 394187. -/
theorem row_139196 : ordinaryPi (FullData.A.row (139196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 394187) := ⟨Elkies28.K28Q039.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139196 : Fin 149155) 394187
    Elkies28.K28Q039.datum314.translatedRoot Elkies28.K28Q039.datum315.translatedRoot Elkies28.K28Q039.datum316.translatedRoot
    Elkies28.K28Q039.datum314.exponent Elkies28.K28Q039.datum315.exponent Elkies28.K28Q039.datum316.exponent
    Elkies28.K28Q039.datum314.root Elkies28.K28Q039.datum315.root Elkies28.K28Q039.datum316.root
    33331 33332 33333
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum314 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum314 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum315 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum315 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum316 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum316 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33333, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139196) =
      [(33331, 2), (33332, 2), (33333, 2)])

/-- Fully split scalar CSR row 139197, above 394249. -/
theorem row_139197 : ordinaryPi (FullData.A.row (139197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 394249) := ⟨Elkies28.K28Q039.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139197 : Fin 149155) 394249
    Elkies28.K28Q039.datum318.translatedRoot Elkies28.K28Q039.datum319.translatedRoot Elkies28.K28Q039.datum320.translatedRoot
    Elkies28.K28Q039.datum318.exponent Elkies28.K28Q039.datum319.exponent Elkies28.K28Q039.datum320.exponent
    Elkies28.K28Q039.datum318.root Elkies28.K28Q039.datum319.root Elkies28.K28Q039.datum320.root
    33335 33336 33337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum318 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum318 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum319 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum319 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum320 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum320 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139197) =
      [(33335, 2), (33336, 2), (33337, 2)])

/-- Fully split scalar CSR row 139198, above 394409. -/
theorem row_139198 : ordinaryPi (FullData.A.row (139198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 394409) := ⟨Elkies28.K28Q039.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139198 : Fin 149155) 394409
    Elkies28.K28Q039.datum328.translatedRoot Elkies28.K28Q039.datum329.translatedRoot Elkies28.K28Q039.datum330.translatedRoot
    Elkies28.K28Q039.datum328.exponent Elkies28.K28Q039.datum329.exponent Elkies28.K28Q039.datum330.exponent
    Elkies28.K28Q039.datum328.root Elkies28.K28Q039.datum329.root Elkies28.K28Q039.datum330.root
    33345 33346 33347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum328 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum328 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum329 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum329 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum330 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum330 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139198) =
      [(33345, 2), (33346, 2), (33347, 2)])

/-- Fully split scalar CSR row 139199, above 394489. -/
theorem row_139199 : ordinaryPi (FullData.A.row (139199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 394489) := ⟨Elkies28.K28Q039.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139199 : Fin 149155) 394489
    Elkies28.K28Q039.datum333.translatedRoot Elkies28.K28Q039.datum334.translatedRoot Elkies28.K28Q039.datum335.translatedRoot
    Elkies28.K28Q039.datum333.exponent Elkies28.K28Q039.datum334.exponent Elkies28.K28Q039.datum335.exponent
    Elkies28.K28Q039.datum333.root Elkies28.K28Q039.datum334.root Elkies28.K28Q039.datum335.root
    33350 33351 33352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum333 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum333 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum334 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum334 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum335 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum335 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139199) =
      [(33350, 2), (33351, 2), (33352, 2)])

/-- Fully split scalar CSR row 139200, above 394577. -/
theorem row_139200 : ordinaryPi (FullData.A.row (139200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 394577) := ⟨Elkies28.K28Q039.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139200 : Fin 149155) 394577
    Elkies28.K28Q039.datum340.translatedRoot Elkies28.K28Q039.datum341.translatedRoot Elkies28.K28Q039.datum342.translatedRoot
    Elkies28.K28Q039.datum340.exponent Elkies28.K28Q039.datum341.exponent Elkies28.K28Q039.datum342.exponent
    Elkies28.K28Q039.datum340.root Elkies28.K28Q039.datum341.root Elkies28.K28Q039.datum342.root
    33357 33358 33359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum340 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum340 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum341 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum341 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum342 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum342 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139200) =
      [(33357, 2), (33358, 2), (33359, 2)])

/-- Fully split scalar CSR row 139201, above 394601. -/
theorem row_139201 : ordinaryPi (FullData.A.row (139201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 394601) := ⟨Elkies28.K28Q039.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139201 : Fin 149155) 394601
    Elkies28.K28Q039.datum344.translatedRoot Elkies28.K28Q039.datum345.translatedRoot Elkies28.K28Q039.datum346.translatedRoot
    Elkies28.K28Q039.datum344.exponent Elkies28.K28Q039.datum345.exponent Elkies28.K28Q039.datum346.exponent
    Elkies28.K28Q039.datum344.root Elkies28.K28Q039.datum345.root Elkies28.K28Q039.datum346.root
    33361 33362 33363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum344 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum344 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum345 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum345 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum346 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum346 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139201) =
      [(33361, 2), (33362, 2), (33363, 2)])

/-- Fully split scalar CSR row 139202, above 394633. -/
theorem row_139202 : ordinaryPi (FullData.A.row (139202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 394633) := ⟨Elkies28.K28Q039.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139202 : Fin 149155) 394633
    Elkies28.K28Q039.datum347.translatedRoot Elkies28.K28Q039.datum348.translatedRoot Elkies28.K28Q039.datum349.translatedRoot
    Elkies28.K28Q039.datum347.exponent Elkies28.K28Q039.datum348.exponent Elkies28.K28Q039.datum349.exponent
    Elkies28.K28Q039.datum347.root Elkies28.K28Q039.datum348.root Elkies28.K28Q039.datum349.root
    33364 33365 33366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum347 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum347 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum348 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum348 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum349 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum349 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139202) =
      [(33364, 2), (33365, 2), (33366, 2)])

/-- Fully split scalar CSR row 139203, above 395159. -/
theorem row_139203 : ordinaryPi (FullData.A.row (139203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 395159) := ⟨Elkies28.K28Q039.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139203 : Fin 149155) 395159
    Elkies28.K28Q039.datum375.translatedRoot Elkies28.K28Q039.datum376.translatedRoot Elkies28.K28Q039.datum377.translatedRoot
    Elkies28.K28Q039.datum375.exponent Elkies28.K28Q039.datum376.exponent Elkies28.K28Q039.datum377.exponent
    Elkies28.K28Q039.datum375.root Elkies28.K28Q039.datum376.root Elkies28.K28Q039.datum377.root
    33392 33393 33394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum375 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum375 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum376 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum376 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum377 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum377 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139203) =
      [(33392, 2), (33393, 2), (33394, 2)])

/-- Fully split scalar CSR row 139204, above 395251. -/
theorem row_139204 : ordinaryPi (FullData.A.row (139204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 395251) := ⟨Elkies28.K28Q039.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139204 : Fin 149155) 395251
    Elkies28.K28Q039.datum381.translatedRoot Elkies28.K28Q039.datum382.translatedRoot Elkies28.K28Q039.datum383.translatedRoot
    Elkies28.K28Q039.datum381.exponent Elkies28.K28Q039.datum382.exponent Elkies28.K28Q039.datum383.exponent
    Elkies28.K28Q039.datum381.root Elkies28.K28Q039.datum382.root Elkies28.K28Q039.datum383.root
    33398 33399 33400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum381 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum381 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum382 ∈ Elkies28.K28C166.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum382 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum383 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum383 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139204) =
      [(33398, 2), (33399, 2), (33400, 2)])

/-- Fully split scalar CSR row 139205, above 395273. -/
theorem row_139205 : ordinaryPi (FullData.A.row (139205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 395273) := ⟨Elkies28.K28Q039.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139205 : Fin 149155) 395273
    Elkies28.K28Q039.datum385.translatedRoot Elkies28.K28Q039.datum386.translatedRoot Elkies28.K28Q039.datum387.translatedRoot
    Elkies28.K28Q039.datum385.exponent Elkies28.K28Q039.datum386.exponent Elkies28.K28Q039.datum387.exponent
    Elkies28.K28Q039.datum385.root Elkies28.K28Q039.datum386.root Elkies28.K28Q039.datum387.root
    33402 33403 33404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum385 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum385 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum386 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum386 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum387 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum387 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139205) =
      [(33402, 2), (33403, 2), (33404, 2)])

/-- Fully split scalar CSR row 139206, above 395287. -/
theorem row_139206 : ordinaryPi (FullData.A.row (139206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 395287) := ⟨Elkies28.K28Q039.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139206 : Fin 149155) 395287
    Elkies28.K28Q039.datum388.translatedRoot Elkies28.K28Q039.datum389.translatedRoot Elkies28.K28Q039.datum390.translatedRoot
    Elkies28.K28Q039.datum388.exponent Elkies28.K28Q039.datum389.exponent Elkies28.K28Q039.datum390.exponent
    Elkies28.K28Q039.datum388.root Elkies28.K28Q039.datum389.root Elkies28.K28Q039.datum390.root
    33405 33406 33407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum388 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum388 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum389 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum389 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum390 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum390 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139206) =
      [(33405, 2), (33406, 2), (33407, 2)])

/-- Fully split scalar CSR row 139207, above 395621. -/
theorem row_139207 : ordinaryPi (FullData.A.row (139207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 395621) := ⟨Elkies28.K28Q040.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139207 : Fin 149155) 395621
    Elkies28.K28Q040.datum002.translatedRoot Elkies28.K28Q040.datum003.translatedRoot Elkies28.K28Q040.datum004.translatedRoot
    Elkies28.K28Q040.datum002.exponent Elkies28.K28Q040.datum003.exponent Elkies28.K28Q040.datum004.exponent
    Elkies28.K28Q040.datum002.root Elkies28.K28Q040.datum003.root Elkies28.K28Q040.datum004.root
    33419 33420 33421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum002 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum002 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum002 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum003 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum003 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum004 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum004 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139207) =
      [(33419, 2), (33420, 2), (33421, 2)])

/-- Fully split scalar CSR row 139208, above 395701. -/
theorem row_139208 : ordinaryPi (FullData.A.row (139208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 395701) := ⟨Elkies28.K28Q040.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139208 : Fin 149155) 395701
    Elkies28.K28Q040.datum006.translatedRoot Elkies28.K28Q040.datum007.translatedRoot Elkies28.K28Q040.datum008.translatedRoot
    Elkies28.K28Q040.datum006.exponent Elkies28.K28Q040.datum007.exponent Elkies28.K28Q040.datum008.exponent
    Elkies28.K28Q040.datum006.root Elkies28.K28Q040.datum007.root Elkies28.K28Q040.datum008.root
    33423 33424 33425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum006 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum006 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum007 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum007 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum008 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum008 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139208) =
      [(33423, 2), (33424, 2), (33425, 2)])

/-- Fully split scalar CSR row 139209, above 396001. -/
theorem row_139209 : ordinaryPi (FullData.A.row (139209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396001) := ⟨Elkies28.K28Q040.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139209 : Fin 149155) 396001
    Elkies28.K28Q040.datum018.translatedRoot Elkies28.K28Q040.datum019.translatedRoot Elkies28.K28Q040.datum020.translatedRoot
    Elkies28.K28Q040.datum018.exponent Elkies28.K28Q040.datum019.exponent Elkies28.K28Q040.datum020.exponent
    Elkies28.K28Q040.datum018.root Elkies28.K28Q040.datum019.root Elkies28.K28Q040.datum020.root
    33435 33436 33437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum018 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum018 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum018 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum019 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum019 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum020 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum020 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139209) =
      [(33435, 2), (33436, 2), (33437, 2)])

/-- Fully split scalar CSR row 139210, above 396107. -/
theorem row_139210 : ordinaryPi (FullData.A.row (139210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396107) := ⟨Elkies28.K28Q040.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139210 : Fin 149155) 396107
    Elkies28.K28Q040.datum027.translatedRoot Elkies28.K28Q040.datum028.translatedRoot Elkies28.K28Q040.datum029.translatedRoot
    Elkies28.K28Q040.datum027.exponent Elkies28.K28Q040.datum028.exponent Elkies28.K28Q040.datum029.exponent
    Elkies28.K28Q040.datum027.root Elkies28.K28Q040.datum028.root Elkies28.K28Q040.datum029.root
    33444 33445 33446
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum027 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum027 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum027 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum028 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum028 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum028 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum029 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum029 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum029 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33446, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139210) =
      [(33444, 2), (33445, 2), (33446, 2)])

/-- Fully split scalar CSR row 139211, above 396157. -/
theorem row_139211 : ordinaryPi (FullData.A.row (139211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396157) := ⟨Elkies28.K28Q040.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139211 : Fin 149155) 396157
    Elkies28.K28Q040.datum030.translatedRoot Elkies28.K28Q040.datum031.translatedRoot Elkies28.K28Q040.datum032.translatedRoot
    Elkies28.K28Q040.datum030.exponent Elkies28.K28Q040.datum031.exponent Elkies28.K28Q040.datum032.exponent
    Elkies28.K28Q040.datum030.root Elkies28.K28Q040.datum031.root Elkies28.K28Q040.datum032.root
    33447 33448 33449
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum030 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum030 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum030 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum031 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum031 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum032 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum032 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum032 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33449, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139211) =
      [(33447, 2), (33448, 2), (33449, 2)])

/-- Fully split scalar CSR row 139212, above 396373. -/
theorem row_139212 : ordinaryPi (FullData.A.row (139212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396373) := ⟨Elkies28.K28Q040.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139212 : Fin 149155) 396373
    Elkies28.K28Q040.datum044.translatedRoot Elkies28.K28Q040.datum045.translatedRoot Elkies28.K28Q040.datum046.translatedRoot
    Elkies28.K28Q040.datum044.exponent Elkies28.K28Q040.datum045.exponent Elkies28.K28Q040.datum046.exponent
    Elkies28.K28Q040.datum044.root Elkies28.K28Q040.datum045.root Elkies28.K28Q040.datum046.root
    33461 33462 33463
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum044 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum044 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum045 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum045 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum045 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum046 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum046 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum046 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33463, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139212) =
      [(33461, 2), (33462, 2), (33463, 2)])

/-- Fully split scalar CSR row 139213, above 396379. -/
theorem row_139213 : ordinaryPi (FullData.A.row (139213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396379) := ⟨Elkies28.K28Q040.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139213 : Fin 149155) 396379
    Elkies28.K28Q040.datum047.translatedRoot Elkies28.K28Q040.datum048.translatedRoot Elkies28.K28Q040.datum049.translatedRoot
    Elkies28.K28Q040.datum047.exponent Elkies28.K28Q040.datum048.exponent Elkies28.K28Q040.datum049.exponent
    Elkies28.K28Q040.datum047.root Elkies28.K28Q040.datum048.root Elkies28.K28Q040.datum049.root
    33464 33465 33466
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum047 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum047 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum048 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum048 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum049 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum049 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum049 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33466, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139213) =
      [(33464, 2), (33465, 2), (33466, 2)])

/-- Fully split scalar CSR row 139214, above 396449. -/
theorem row_139214 : ordinaryPi (FullData.A.row (139214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396449) := ⟨Elkies28.K28Q040.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139214 : Fin 149155) 396449
    Elkies28.K28Q040.datum053.translatedRoot Elkies28.K28Q040.datum054.translatedRoot Elkies28.K28Q040.datum055.translatedRoot
    Elkies28.K28Q040.datum053.exponent Elkies28.K28Q040.datum054.exponent Elkies28.K28Q040.datum055.exponent
    Elkies28.K28Q040.datum053.root Elkies28.K28Q040.datum054.root Elkies28.K28Q040.datum055.root
    33470 33471 33472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum053 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum053 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum054 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum054 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum055 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum055 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139214) =
      [(33470, 2), (33471, 2), (33472, 2)])

/-- Fully split scalar CSR row 139215, above 396523. -/
theorem row_139215 : ordinaryPi (FullData.A.row (139215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396523) := ⟨Elkies28.K28Q040.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139215 : Fin 149155) 396523
    Elkies28.K28Q040.datum057.translatedRoot Elkies28.K28Q040.datum058.translatedRoot Elkies28.K28Q040.datum059.translatedRoot
    Elkies28.K28Q040.datum057.exponent Elkies28.K28Q040.datum058.exponent Elkies28.K28Q040.datum059.exponent
    Elkies28.K28Q040.datum057.root Elkies28.K28Q040.datum058.root Elkies28.K28Q040.datum059.root
    33474 33475 33476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum057 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum057 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum058 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum058 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum059 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum059 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139215) =
      [(33474, 2), (33475, 2), (33476, 2)])

/-- Fully split scalar CSR row 139216, above 396541. -/
theorem row_139216 : ordinaryPi (FullData.A.row (139216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396541) := ⟨Elkies28.K28Q040.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139216 : Fin 149155) 396541
    Elkies28.K28Q040.datum061.translatedRoot Elkies28.K28Q040.datum062.translatedRoot Elkies28.K28Q040.datum063.translatedRoot
    Elkies28.K28Q040.datum061.exponent Elkies28.K28Q040.datum062.exponent Elkies28.K28Q040.datum063.exponent
    Elkies28.K28Q040.datum061.root Elkies28.K28Q040.datum062.root Elkies28.K28Q040.datum063.root
    33478 33479 33480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum061 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum061 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum062 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum062 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum063 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum063 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139216) =
      [(33478, 2), (33479, 2), (33480, 2)])

/-- Fully split scalar CSR row 139217, above 396563. -/
theorem row_139217 : ordinaryPi (FullData.A.row (139217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396563) := ⟨Elkies28.K28Q040.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139217 : Fin 149155) 396563
    Elkies28.K28Q040.datum065.translatedRoot Elkies28.K28Q040.datum066.translatedRoot Elkies28.K28Q040.datum067.translatedRoot
    Elkies28.K28Q040.datum065.exponent Elkies28.K28Q040.datum066.exponent Elkies28.K28Q040.datum067.exponent
    Elkies28.K28Q040.datum065.root Elkies28.K28Q040.datum066.root Elkies28.K28Q040.datum067.root
    33482 33483 33484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum065 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum065 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum066 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum066 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum067 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum067 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139217) =
      [(33482, 2), (33483, 2), (33484, 2)])

/-- Fully split scalar CSR row 139218, above 396619. -/
theorem row_139218 : ordinaryPi (FullData.A.row (139218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396619) := ⟨Elkies28.K28Q040.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139218 : Fin 149155) 396619
    Elkies28.K28Q040.datum069.translatedRoot Elkies28.K28Q040.datum070.translatedRoot Elkies28.K28Q040.datum071.translatedRoot
    Elkies28.K28Q040.datum069.exponent Elkies28.K28Q040.datum070.exponent Elkies28.K28Q040.datum071.exponent
    Elkies28.K28Q040.datum069.root Elkies28.K28Q040.datum070.root Elkies28.K28Q040.datum071.root
    33486 33487 33488
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum069 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum069 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum070 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum070 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum071 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum071 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33488, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139218) =
      [(33486, 2), (33487, 2), (33488, 2)])

/-- Fully split scalar CSR row 139219, above 396629. -/
theorem row_139219 : ordinaryPi (FullData.A.row (139219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396629) := ⟨Elkies28.K28Q040.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139219 : Fin 149155) 396629
    Elkies28.K28Q040.datum072.translatedRoot Elkies28.K28Q040.datum073.translatedRoot Elkies28.K28Q040.datum074.translatedRoot
    Elkies28.K28Q040.datum072.exponent Elkies28.K28Q040.datum073.exponent Elkies28.K28Q040.datum074.exponent
    Elkies28.K28Q040.datum072.root Elkies28.K28Q040.datum073.root Elkies28.K28Q040.datum074.root
    33489 33490 33491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum072 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum072 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum073 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum073 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum074 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum074 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum074 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139219) =
      [(33489, 2), (33490, 2), (33491, 2)])

/-- Fully split scalar CSR row 139220, above 396679. -/
theorem row_139220 : ordinaryPi (FullData.A.row (139220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396679) := ⟨Elkies28.K28Q040.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139220 : Fin 149155) 396679
    Elkies28.K28Q040.datum079.translatedRoot Elkies28.K28Q040.datum080.translatedRoot Elkies28.K28Q040.datum081.translatedRoot
    Elkies28.K28Q040.datum079.exponent Elkies28.K28Q040.datum080.exponent Elkies28.K28Q040.datum081.exponent
    Elkies28.K28Q040.datum079.root Elkies28.K28Q040.datum080.root Elkies28.K28Q040.datum081.root
    33496 33497 33498
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum079 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum079 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum080 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum080 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum081 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum081 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33498, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139220) =
      [(33496, 2), (33497, 2), (33498, 2)])

/-- Fully split scalar CSR row 139221, above 396709. -/
theorem row_139221 : ordinaryPi (FullData.A.row (139221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396709) := ⟨Elkies28.K28Q040.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139221 : Fin 149155) 396709
    Elkies28.K28Q040.datum082.translatedRoot Elkies28.K28Q040.datum083.translatedRoot Elkies28.K28Q040.datum084.translatedRoot
    Elkies28.K28Q040.datum082.exponent Elkies28.K28Q040.datum083.exponent Elkies28.K28Q040.datum084.exponent
    Elkies28.K28Q040.datum082.root Elkies28.K28Q040.datum083.root Elkies28.K28Q040.datum084.root
    33499 33500 33501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum082 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum082 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum082 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum083 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum083 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum084 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum084 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139221) =
      [(33499, 2), (33500, 2), (33501, 2)])

/-- Fully split scalar CSR row 139222, above 396937. -/
theorem row_139222 : ordinaryPi (FullData.A.row (139222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396937) := ⟨Elkies28.K28Q040.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139222 : Fin 149155) 396937
    Elkies28.K28Q040.datum093.translatedRoot Elkies28.K28Q040.datum094.translatedRoot Elkies28.K28Q040.datum095.translatedRoot
    Elkies28.K28Q040.datum093.exponent Elkies28.K28Q040.datum094.exponent Elkies28.K28Q040.datum095.exponent
    Elkies28.K28Q040.datum093.root Elkies28.K28Q040.datum094.root Elkies28.K28Q040.datum095.root
    33510 33511 33512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum093 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum093 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum094 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum094 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum095 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum095 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139222) =
      [(33510, 2), (33511, 2), (33512, 2)])

/-- Fully split scalar CSR row 139223, above 396997. -/
theorem row_139223 : ordinaryPi (FullData.A.row (139223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 396997) := ⟨Elkies28.K28Q040.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139223 : Fin 149155) 396997
    Elkies28.K28Q040.datum099.translatedRoot Elkies28.K28Q040.datum100.translatedRoot Elkies28.K28Q040.datum101.translatedRoot
    Elkies28.K28Q040.datum099.exponent Elkies28.K28Q040.datum100.exponent Elkies28.K28Q040.datum101.exponent
    Elkies28.K28Q040.datum099.root Elkies28.K28Q040.datum100.root Elkies28.K28Q040.datum101.root
    33516 33517 33518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum099 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum099 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum100 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum100 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum101 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum101 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139223) =
      [(33516, 2), (33517, 2), (33518, 2)])

/-- Fully split scalar CSR row 139224, above 397037. -/
theorem row_139224 : ordinaryPi (FullData.A.row (139224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 397037) := ⟨Elkies28.K28Q040.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139224 : Fin 149155) 397037
    Elkies28.K28Q040.datum104.translatedRoot Elkies28.K28Q040.datum105.translatedRoot Elkies28.K28Q040.datum106.translatedRoot
    Elkies28.K28Q040.datum104.exponent Elkies28.K28Q040.datum105.exponent Elkies28.K28Q040.datum106.exponent
    Elkies28.K28Q040.datum104.root Elkies28.K28Q040.datum105.root Elkies28.K28Q040.datum106.root
    33521 33522 33523
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum104 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum104 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum104 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum105 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum105 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum105 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum106 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum106 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum106 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33523, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139224) =
      [(33521, 2), (33522, 2), (33523, 2)])

/-- Fully split scalar CSR row 139225, above 397093. -/
theorem row_139225 : ordinaryPi (FullData.A.row (139225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 397093) := ⟨Elkies28.K28Q040.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139225 : Fin 149155) 397093
    Elkies28.K28Q040.datum109.translatedRoot Elkies28.K28Q040.datum110.translatedRoot Elkies28.K28Q040.datum111.translatedRoot
    Elkies28.K28Q040.datum109.exponent Elkies28.K28Q040.datum110.exponent Elkies28.K28Q040.datum111.exponent
    Elkies28.K28Q040.datum109.root Elkies28.K28Q040.datum110.root Elkies28.K28Q040.datum111.root
    33526 33527 33528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum109 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum109 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum109 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum110 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum110 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum111 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum111 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139225) =
      [(33526, 2), (33527, 2), (33528, 2)])

/-- Fully split scalar CSR row 139226, above 397127. -/
theorem row_139226 : ordinaryPi (FullData.A.row (139226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 397127) := ⟨Elkies28.K28Q040.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139226 : Fin 149155) 397127
    Elkies28.K28Q040.datum113.translatedRoot Elkies28.K28Q040.datum114.translatedRoot Elkies28.K28Q040.datum115.translatedRoot
    Elkies28.K28Q040.datum113.exponent Elkies28.K28Q040.datum114.exponent Elkies28.K28Q040.datum115.exponent
    Elkies28.K28Q040.datum113.root Elkies28.K28Q040.datum114.root Elkies28.K28Q040.datum115.root
    33530 33531 33532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum113 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum113 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum113 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum114 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum114 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum115 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum115 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139226) =
      [(33530, 2), (33531, 2), (33532, 2)])

/-- Fully split scalar CSR row 139227, above 397151. -/
theorem row_139227 : ordinaryPi (FullData.A.row (139227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 397151) := ⟨Elkies28.K28Q040.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139227 : Fin 149155) 397151
    Elkies28.K28Q040.datum116.translatedRoot Elkies28.K28Q040.datum117.translatedRoot Elkies28.K28Q040.datum118.translatedRoot
    Elkies28.K28Q040.datum116.exponent Elkies28.K28Q040.datum117.exponent Elkies28.K28Q040.datum118.exponent
    Elkies28.K28Q040.datum116.root Elkies28.K28Q040.datum117.root Elkies28.K28Q040.datum118.root
    33533 33534 33535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum116 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum116 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum117 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum117 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum117 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum118 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum118 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum118 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139227) =
      [(33533, 2), (33534, 2), (33535, 2)])

/-- Fully split scalar CSR row 139228, above 397301. -/
theorem row_139228 : ordinaryPi (FullData.A.row (139228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 397301) := ⟨Elkies28.K28Q040.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139228 : Fin 149155) 397301
    Elkies28.K28Q040.datum124.translatedRoot Elkies28.K28Q040.datum125.translatedRoot Elkies28.K28Q040.datum126.translatedRoot
    Elkies28.K28Q040.datum124.exponent Elkies28.K28Q040.datum125.exponent Elkies28.K28Q040.datum126.exponent
    Elkies28.K28Q040.datum124.root Elkies28.K28Q040.datum125.root Elkies28.K28Q040.datum126.root
    33541 33542 33543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum124 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum124 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum125 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum125 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum126 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum126 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum126 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139228) =
      [(33541, 2), (33542, 2), (33543, 2)])

/-- Fully split scalar CSR row 139229, above 397379. -/
theorem row_139229 : ordinaryPi (FullData.A.row (139229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 397379) := ⟨Elkies28.K28Q040.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139229 : Fin 149155) 397379
    Elkies28.K28Q040.datum128.translatedRoot Elkies28.K28Q040.datum129.translatedRoot Elkies28.K28Q040.datum130.translatedRoot
    Elkies28.K28Q040.datum128.exponent Elkies28.K28Q040.datum129.exponent Elkies28.K28Q040.datum130.exponent
    Elkies28.K28Q040.datum128.root Elkies28.K28Q040.datum129.root Elkies28.K28Q040.datum130.root
    33545 33546 33547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum128 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum128 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum129 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum129 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum130 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum130 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum130 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139229) =
      [(33545, 2), (33546, 2), (33547, 2)])

/-- Fully split scalar CSR row 139230, above 397517. -/
theorem row_139230 : ordinaryPi (FullData.A.row (139230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 397517) := ⟨Elkies28.K28Q040.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139230 : Fin 149155) 397517
    Elkies28.K28Q040.datum136.translatedRoot Elkies28.K28Q040.datum137.translatedRoot Elkies28.K28Q040.datum138.translatedRoot
    Elkies28.K28Q040.datum136.exponent Elkies28.K28Q040.datum137.exponent Elkies28.K28Q040.datum138.exponent
    Elkies28.K28Q040.datum136.root Elkies28.K28Q040.datum137.root Elkies28.K28Q040.datum138.root
    33553 33554 33555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum136 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum136 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum137 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum137 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum138 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum138 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139230) =
      [(33553, 2), (33554, 2), (33555, 2)])

/-- Fully split scalar CSR row 139231, above 397547. -/
theorem row_139231 : ordinaryPi (FullData.A.row (139231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 397547) := ⟨Elkies28.K28Q040.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139231 : Fin 149155) 397547
    Elkies28.K28Q040.datum141.translatedRoot Elkies28.K28Q040.datum142.translatedRoot Elkies28.K28Q040.datum143.translatedRoot
    Elkies28.K28Q040.datum141.exponent Elkies28.K28Q040.datum142.exponent Elkies28.K28Q040.datum143.exponent
    Elkies28.K28Q040.datum141.root Elkies28.K28Q040.datum142.root Elkies28.K28Q040.datum143.root
    33558 33559 33560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum141 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum141 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum142 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum142 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum143 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum143 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum143 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139231) =
      [(33558, 2), (33559, 2), (33560, 2)])

/-- Fully split scalar CSR row 139232, above 397549. -/
theorem row_139232 : ordinaryPi (FullData.A.row (139232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 397549) := ⟨Elkies28.K28Q040.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139232 : Fin 149155) 397549
    Elkies28.K28Q040.datum144.translatedRoot Elkies28.K28Q040.datum145.translatedRoot Elkies28.K28Q040.datum146.translatedRoot
    Elkies28.K28Q040.datum144.exponent Elkies28.K28Q040.datum145.exponent Elkies28.K28Q040.datum146.exponent
    Elkies28.K28Q040.datum144.root Elkies28.K28Q040.datum145.root Elkies28.K28Q040.datum146.root
    33561 33562 33563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum144 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum144 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum144 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum145 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum145 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum146 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum146 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139232) =
      [(33561, 2), (33562, 2), (33563, 2)])

/-- Fully split scalar CSR row 139233, above 397673. -/
theorem row_139233 : ordinaryPi (FullData.A.row (139233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 397673) := ⟨Elkies28.K28Q040.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139233 : Fin 149155) 397673
    Elkies28.K28Q040.datum150.translatedRoot Elkies28.K28Q040.datum151.translatedRoot Elkies28.K28Q040.datum152.translatedRoot
    Elkies28.K28Q040.datum150.exponent Elkies28.K28Q040.datum151.exponent Elkies28.K28Q040.datum152.exponent
    Elkies28.K28Q040.datum150.root Elkies28.K28Q040.datum151.root Elkies28.K28Q040.datum152.root
    33567 33568 33569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum150 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum150 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum151 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum151 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum151 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum152 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum152 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum152 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139233) =
      [(33567, 2), (33568, 2), (33569, 2)])

/-- Fully split scalar CSR row 139234, above 397729. -/
theorem row_139234 : ordinaryPi (FullData.A.row (139234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 397729) := ⟨Elkies28.K28Q040.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139234 : Fin 149155) 397729
    Elkies28.K28Q040.datum154.translatedRoot Elkies28.K28Q040.datum155.translatedRoot Elkies28.K28Q040.datum156.translatedRoot
    Elkies28.K28Q040.datum154.exponent Elkies28.K28Q040.datum155.exponent Elkies28.K28Q040.datum156.exponent
    Elkies28.K28Q040.datum154.root Elkies28.K28Q040.datum155.root Elkies28.K28Q040.datum156.root
    33571 33572 33573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum154 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum154 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum155 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum155 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum156 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum156 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139234) =
      [(33571, 2), (33572, 2), (33573, 2)])

/-- Fully split scalar CSR row 139235, above 397799. -/
theorem row_139235 : ordinaryPi (FullData.A.row (139235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 397799) := ⟨Elkies28.K28Q040.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139235 : Fin 149155) 397799
    Elkies28.K28Q040.datum161.translatedRoot Elkies28.K28Q040.datum162.translatedRoot Elkies28.K28Q040.datum163.translatedRoot
    Elkies28.K28Q040.datum161.exponent Elkies28.K28Q040.datum162.exponent Elkies28.K28Q040.datum163.exponent
    Elkies28.K28Q040.datum161.root Elkies28.K28Q040.datum162.root Elkies28.K28Q040.datum163.root
    33578 33579 33580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum161 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum161 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum162 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum162 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum162 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum163 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum163 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139235) =
      [(33578, 2), (33579, 2), (33580, 2)])

/-- Fully split scalar CSR row 139236, above 398039. -/
theorem row_139236 : ordinaryPi (FullData.A.row (139236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398039) := ⟨Elkies28.K28Q040.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139236 : Fin 149155) 398039
    Elkies28.K28Q040.datum174.translatedRoot Elkies28.K28Q040.datum175.translatedRoot Elkies28.K28Q040.datum176.translatedRoot
    Elkies28.K28Q040.datum174.exponent Elkies28.K28Q040.datum175.exponent Elkies28.K28Q040.datum176.exponent
    Elkies28.K28Q040.datum174.root Elkies28.K28Q040.datum175.root Elkies28.K28Q040.datum176.root
    33591 33592 33593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum174 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum174 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum175 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum175 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum176 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum176 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139236) =
      [(33591, 2), (33592, 2), (33593, 2)])

/-- Fully split scalar CSR row 139237, above 398129. -/
theorem row_139237 : ordinaryPi (FullData.A.row (139237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398129) := ⟨Elkies28.K28Q040.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139237 : Fin 149155) 398129
    Elkies28.K28Q040.datum180.translatedRoot Elkies28.K28Q040.datum181.translatedRoot Elkies28.K28Q040.datum182.translatedRoot
    Elkies28.K28Q040.datum180.exponent Elkies28.K28Q040.datum181.exponent Elkies28.K28Q040.datum182.exponent
    Elkies28.K28Q040.datum180.root Elkies28.K28Q040.datum181.root Elkies28.K28Q040.datum182.root
    33597 33598 33599
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum180 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum180 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum181 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum181 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum182 ∈ Elkies28.K28C167.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum182 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33599, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139237) =
      [(33597, 2), (33598, 2), (33599, 2)])

/-- Fully split scalar CSR row 139238, above 398227. -/
theorem row_139238 : ordinaryPi (FullData.A.row (139238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398227) := ⟨Elkies28.K28Q040.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139238 : Fin 149155) 398227
    Elkies28.K28Q040.datum187.translatedRoot Elkies28.K28Q040.datum188.translatedRoot Elkies28.K28Q040.datum189.translatedRoot
    Elkies28.K28Q040.datum187.exponent Elkies28.K28Q040.datum188.exponent Elkies28.K28Q040.datum189.exponent
    Elkies28.K28Q040.datum187.root Elkies28.K28Q040.datum188.root Elkies28.K28Q040.datum189.root
    33604 33605 33606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum187 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum187 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum187 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum188 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum188 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum188 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum189 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum189 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139238) =
      [(33604, 2), (33605, 2), (33606, 2)])

/-- Fully split scalar CSR row 139239, above 398261. -/
theorem row_139239 : ordinaryPi (FullData.A.row (139239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398261) := ⟨Elkies28.K28Q040.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139239 : Fin 149155) 398261
    Elkies28.K28Q040.datum191.translatedRoot Elkies28.K28Q040.datum192.translatedRoot Elkies28.K28Q040.datum193.translatedRoot
    Elkies28.K28Q040.datum191.exponent Elkies28.K28Q040.datum192.exponent Elkies28.K28Q040.datum193.exponent
    Elkies28.K28Q040.datum191.root Elkies28.K28Q040.datum192.root Elkies28.K28Q040.datum193.root
    33608 33609 33610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum191 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum191 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum192 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum192 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum193 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum193 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139239) =
      [(33608, 2), (33609, 2), (33610, 2)])

/-- Fully split scalar CSR row 139240, above 398303. -/
theorem row_139240 : ordinaryPi (FullData.A.row (139240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398303) := ⟨Elkies28.K28Q040.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139240 : Fin 149155) 398303
    Elkies28.K28Q040.datum196.translatedRoot Elkies28.K28Q040.datum197.translatedRoot Elkies28.K28Q040.datum198.translatedRoot
    Elkies28.K28Q040.datum196.exponent Elkies28.K28Q040.datum197.exponent Elkies28.K28Q040.datum198.exponent
    Elkies28.K28Q040.datum196.root Elkies28.K28Q040.datum197.root Elkies28.K28Q040.datum198.root
    33613 33614 33615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum196 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum196 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum197 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum197 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum198 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum198 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139240) =
      [(33613, 2), (33614, 2), (33615, 2)])

/-- Fully split scalar CSR row 139241, above 398357. -/
theorem row_139241 : ordinaryPi (FullData.A.row (139241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398357) := ⟨Elkies28.K28Q040.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139241 : Fin 149155) 398357
    Elkies28.K28Q040.datum202.translatedRoot Elkies28.K28Q040.datum203.translatedRoot Elkies28.K28Q040.datum204.translatedRoot
    Elkies28.K28Q040.datum202.exponent Elkies28.K28Q040.datum203.exponent Elkies28.K28Q040.datum204.exponent
    Elkies28.K28Q040.datum202.root Elkies28.K28Q040.datum203.root Elkies28.K28Q040.datum204.root
    33619 33620 33621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum202 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum202 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum203 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum203 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum204 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum204 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139241) =
      [(33619, 2), (33620, 2), (33621, 2)])

/-- Fully split scalar CSR row 139242, above 398393. -/
theorem row_139242 : ordinaryPi (FullData.A.row (139242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398393) := ⟨Elkies28.K28Q040.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139242 : Fin 149155) 398393
    Elkies28.K28Q040.datum206.translatedRoot Elkies28.K28Q040.datum207.translatedRoot Elkies28.K28Q040.datum208.translatedRoot
    Elkies28.K28Q040.datum206.exponent Elkies28.K28Q040.datum207.exponent Elkies28.K28Q040.datum208.exponent
    Elkies28.K28Q040.datum206.root Elkies28.K28Q040.datum207.root Elkies28.K28Q040.datum208.root
    33623 33624 33625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum206 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum206 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum207 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum207 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum208 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum208 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139242) =
      [(33623, 2), (33624, 2), (33625, 2)])

/-- Fully split scalar CSR row 139243, above 398467. -/
theorem row_139243 : ordinaryPi (FullData.A.row (139243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398467) := ⟨Elkies28.K28Q040.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139243 : Fin 149155) 398467
    Elkies28.K28Q040.datum212.translatedRoot Elkies28.K28Q040.datum213.translatedRoot Elkies28.K28Q040.datum214.translatedRoot
    Elkies28.K28Q040.datum212.exponent Elkies28.K28Q040.datum213.exponent Elkies28.K28Q040.datum214.exponent
    Elkies28.K28Q040.datum212.root Elkies28.K28Q040.datum213.root Elkies28.K28Q040.datum214.root
    33629 33630 33631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum212 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum212 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum213 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum213 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum214 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum214 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139243) =
      [(33629, 2), (33630, 2), (33631, 2)])

/-- Fully split scalar CSR row 139244, above 398539. -/
theorem row_139244 : ordinaryPi (FullData.A.row (139244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398539) := ⟨Elkies28.K28Q040.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139244 : Fin 149155) 398539
    Elkies28.K28Q040.datum216.translatedRoot Elkies28.K28Q040.datum217.translatedRoot Elkies28.K28Q040.datum218.translatedRoot
    Elkies28.K28Q040.datum216.exponent Elkies28.K28Q040.datum217.exponent Elkies28.K28Q040.datum218.exponent
    Elkies28.K28Q040.datum216.root Elkies28.K28Q040.datum217.root Elkies28.K28Q040.datum218.root
    33633 33634 33635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum216 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum216 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum217 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum217 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum218 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum218 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139244) =
      [(33633, 2), (33634, 2), (33635, 2)])

/-- Fully split scalar CSR row 139245, above 398543. -/
theorem row_139245 : ordinaryPi (FullData.A.row (139245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398543) := ⟨Elkies28.K28Q040.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139245 : Fin 149155) 398543
    Elkies28.K28Q040.datum219.translatedRoot Elkies28.K28Q040.datum220.translatedRoot Elkies28.K28Q040.datum221.translatedRoot
    Elkies28.K28Q040.datum219.exponent Elkies28.K28Q040.datum220.exponent Elkies28.K28Q040.datum221.exponent
    Elkies28.K28Q040.datum219.root Elkies28.K28Q040.datum220.root Elkies28.K28Q040.datum221.root
    33636 33637 33638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum219 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum219 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum220 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum220 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum221 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum221 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139245) =
      [(33636, 2), (33637, 2), (33638, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
