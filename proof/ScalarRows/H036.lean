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
/-- Fully split scalar CSR row 137246, above 243011. -/
theorem row_137246 : ordinaryPi (FullData.A.row (137246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243011) := ⟨Elkies28.K28Q010.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137246 : Fin 149155) 243011
    Elkies28.K28Q010.datum075.translatedRoot Elkies28.K28Q010.datum076.translatedRoot Elkies28.K28Q010.datum077.translatedRoot
    Elkies28.K28Q010.datum075.exponent Elkies28.K28Q010.datum076.exponent Elkies28.K28Q010.datum077.exponent
    Elkies28.K28Q010.datum075.root Elkies28.K28Q010.datum076.root Elkies28.K28Q010.datum077.root
    21492 21493 21494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum075 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum075 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum076 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum076 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum077 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum077 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum077 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137246) =
      [(21492, 2), (21493, 2), (21494, 2)])

/-- Fully split scalar CSR row 137247, above 243073. -/
theorem row_137247 : ordinaryPi (FullData.A.row (137247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243073) := ⟨Elkies28.K28Q010.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137247 : Fin 149155) 243073
    Elkies28.K28Q010.datum078.translatedRoot Elkies28.K28Q010.datum079.translatedRoot Elkies28.K28Q010.datum080.translatedRoot
    Elkies28.K28Q010.datum078.exponent Elkies28.K28Q010.datum079.exponent Elkies28.K28Q010.datum080.exponent
    Elkies28.K28Q010.datum078.root Elkies28.K28Q010.datum079.root Elkies28.K28Q010.datum080.root
    21495 21496 21497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum078 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum078 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum079 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum079 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum080 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum080 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137247) =
      [(21495, 2), (21496, 2), (21497, 2)])

/-- Fully split scalar CSR row 137248, above 243109. -/
theorem row_137248 : ordinaryPi (FullData.A.row (137248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243109) := ⟨Elkies28.K28Q010.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137248 : Fin 149155) 243109
    Elkies28.K28Q010.datum083.translatedRoot Elkies28.K28Q010.datum084.translatedRoot Elkies28.K28Q010.datum085.translatedRoot
    Elkies28.K28Q010.datum083.exponent Elkies28.K28Q010.datum084.exponent Elkies28.K28Q010.datum085.exponent
    Elkies28.K28Q010.datum083.root Elkies28.K28Q010.datum084.root Elkies28.K28Q010.datum085.root
    21500 21501 21502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum083 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum083 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum084 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum084 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum085 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum085 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137248) =
      [(21500, 2), (21501, 2), (21502, 2)])

/-- Fully split scalar CSR row 137249, above 243119. -/
theorem row_137249 : ordinaryPi (FullData.A.row (137249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243119) := ⟨Elkies28.K28Q010.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137249 : Fin 149155) 243119
    Elkies28.K28Q010.datum086.translatedRoot Elkies28.K28Q010.datum087.translatedRoot Elkies28.K28Q010.datum088.translatedRoot
    Elkies28.K28Q010.datum086.exponent Elkies28.K28Q010.datum087.exponent Elkies28.K28Q010.datum088.exponent
    Elkies28.K28Q010.datum086.root Elkies28.K28Q010.datum087.root Elkies28.K28Q010.datum088.root
    21503 21504 21505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum086 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum086 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum087 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum087 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum087 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum088 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum088 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137249) =
      [(21503, 2), (21504, 2), (21505, 2)])

/-- Fully split scalar CSR row 137250, above 243121. -/
theorem row_137250 : ordinaryPi (FullData.A.row (137250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243121) := ⟨Elkies28.K28Q010.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137250 : Fin 149155) 243121
    Elkies28.K28Q010.datum089.translatedRoot Elkies28.K28Q010.datum090.translatedRoot Elkies28.K28Q010.datum091.translatedRoot
    Elkies28.K28Q010.datum089.exponent Elkies28.K28Q010.datum090.exponent Elkies28.K28Q010.datum091.exponent
    Elkies28.K28Q010.datum089.root Elkies28.K28Q010.datum090.root Elkies28.K28Q010.datum091.root
    21506 21507 21508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum089 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum089 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum089 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum090 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum090 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum091 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum091 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137250) =
      [(21506, 2), (21507, 2), (21508, 2)])

/-- Fully split scalar CSR row 137251, above 243149. -/
theorem row_137251 : ordinaryPi (FullData.A.row (137251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243149) := ⟨Elkies28.K28Q010.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137251 : Fin 149155) 243149
    Elkies28.K28Q010.datum093.translatedRoot Elkies28.K28Q010.datum094.translatedRoot Elkies28.K28Q010.datum095.translatedRoot
    Elkies28.K28Q010.datum093.exponent Elkies28.K28Q010.datum094.exponent Elkies28.K28Q010.datum095.exponent
    Elkies28.K28Q010.datum093.root Elkies28.K28Q010.datum094.root Elkies28.K28Q010.datum095.root
    21510 21511 21512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum093 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum093 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum094 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum094 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum095 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum095 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137251) =
      [(21510, 2), (21511, 2), (21512, 2)])

/-- Fully split scalar CSR row 137252, above 243161. -/
theorem row_137252 : ordinaryPi (FullData.A.row (137252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243161) := ⟨Elkies28.K28Q010.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137252 : Fin 149155) 243161
    Elkies28.K28Q010.datum096.translatedRoot Elkies28.K28Q010.datum097.translatedRoot Elkies28.K28Q010.datum098.translatedRoot
    Elkies28.K28Q010.datum096.exponent Elkies28.K28Q010.datum097.exponent Elkies28.K28Q010.datum098.exponent
    Elkies28.K28Q010.datum096.root Elkies28.K28Q010.datum097.root Elkies28.K28Q010.datum098.root
    21513 21514 21515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum096 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum096 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum097 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum097 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum098 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum098 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137252) =
      [(21513, 2), (21514, 2), (21515, 2)])

/-- Fully split scalar CSR row 137253, above 243263. -/
theorem row_137253 : ordinaryPi (FullData.A.row (137253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243263) := ⟨Elkies28.K28Q010.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137253 : Fin 149155) 243263
    Elkies28.K28Q010.datum104.translatedRoot Elkies28.K28Q010.datum105.translatedRoot Elkies28.K28Q010.datum106.translatedRoot
    Elkies28.K28Q010.datum104.exponent Elkies28.K28Q010.datum105.exponent Elkies28.K28Q010.datum106.exponent
    Elkies28.K28Q010.datum104.root Elkies28.K28Q010.datum105.root Elkies28.K28Q010.datum106.root
    21521 21522 21523
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum104 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum104 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum105 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum105 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum106 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum106 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21523, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137253) =
      [(21521, 2), (21522, 2), (21523, 2)])

/-- Fully split scalar CSR row 137254, above 243311. -/
theorem row_137254 : ordinaryPi (FullData.A.row (137254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243311) := ⟨Elkies28.K28Q010.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137254 : Fin 149155) 243311
    Elkies28.K28Q010.datum107.translatedRoot Elkies28.K28Q010.datum108.translatedRoot Elkies28.K28Q010.datum109.translatedRoot
    Elkies28.K28Q010.datum107.exponent Elkies28.K28Q010.datum108.exponent Elkies28.K28Q010.datum109.exponent
    Elkies28.K28Q010.datum107.root Elkies28.K28Q010.datum108.root Elkies28.K28Q010.datum109.root
    21524 21525 21526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum107 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum107 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum108 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum108 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum109 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum109 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137254) =
      [(21524, 2), (21525, 2), (21526, 2)])

/-- Fully split scalar CSR row 137255, above 243421. -/
theorem row_137255 : ordinaryPi (FullData.A.row (137255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243421) := ⟨Elkies28.K28Q010.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137255 : Fin 149155) 243421
    Elkies28.K28Q010.datum112.translatedRoot Elkies28.K28Q010.datum113.translatedRoot Elkies28.K28Q010.datum114.translatedRoot
    Elkies28.K28Q010.datum112.exponent Elkies28.K28Q010.datum113.exponent Elkies28.K28Q010.datum114.exponent
    Elkies28.K28Q010.datum112.root Elkies28.K28Q010.datum113.root Elkies28.K28Q010.datum114.root
    21529 21530 21531
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum112 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum112 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum113 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum113 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum114 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum114 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21531, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137255) =
      [(21529, 2), (21530, 2), (21531, 2)])

/-- Fully split scalar CSR row 137256, above 243469. -/
theorem row_137256 : ordinaryPi (FullData.A.row (137256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243469) := ⟨Elkies28.K28Q010.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137256 : Fin 149155) 243469
    Elkies28.K28Q010.datum117.translatedRoot Elkies28.K28Q010.datum118.translatedRoot Elkies28.K28Q010.datum119.translatedRoot
    Elkies28.K28Q010.datum117.exponent Elkies28.K28Q010.datum118.exponent Elkies28.K28Q010.datum119.exponent
    Elkies28.K28Q010.datum117.root Elkies28.K28Q010.datum118.root Elkies28.K28Q010.datum119.root
    21534 21535 21536
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum117 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum117 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum118 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum118 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum119 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum119 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21536, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137256) =
      [(21534, 2), (21535, 2), (21536, 2)])

/-- Fully split scalar CSR row 137257, above 243517. -/
theorem row_137257 : ordinaryPi (FullData.A.row (137257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243517) := ⟨Elkies28.K28Q010.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137257 : Fin 149155) 243517
    Elkies28.K28Q010.datum121.translatedRoot Elkies28.K28Q010.datum122.translatedRoot Elkies28.K28Q010.datum123.translatedRoot
    Elkies28.K28Q010.datum121.exponent Elkies28.K28Q010.datum122.exponent Elkies28.K28Q010.datum123.exponent
    Elkies28.K28Q010.datum121.root Elkies28.K28Q010.datum122.root Elkies28.K28Q010.datum123.root
    21538 21539 21540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum121 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum121 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum121 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum122 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum122 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum122 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum123 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum123 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum123 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137257) =
      [(21538, 2), (21539, 2), (21540, 2)])

/-- Fully split scalar CSR row 137258, above 243533. -/
theorem row_137258 : ordinaryPi (FullData.A.row (137258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243533) := ⟨Elkies28.K28Q010.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137258 : Fin 149155) 243533
    Elkies28.K28Q010.datum125.translatedRoot Elkies28.K28Q010.datum126.translatedRoot Elkies28.K28Q010.datum127.translatedRoot
    Elkies28.K28Q010.datum125.exponent Elkies28.K28Q010.datum126.exponent Elkies28.K28Q010.datum127.exponent
    Elkies28.K28Q010.datum125.root Elkies28.K28Q010.datum126.root Elkies28.K28Q010.datum127.root
    21542 21543 21544
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum125 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum125 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum126 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum126 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum127 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum127 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum127 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21544, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137258) =
      [(21542, 2), (21543, 2), (21544, 2)])

/-- Fully split scalar CSR row 137259, above 243671. -/
theorem row_137259 : ordinaryPi (FullData.A.row (137259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243671) := ⟨Elkies28.K28Q010.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137259 : Fin 149155) 243671
    Elkies28.K28Q010.datum134.translatedRoot Elkies28.K28Q010.datum135.translatedRoot Elkies28.K28Q010.datum136.translatedRoot
    Elkies28.K28Q010.datum134.exponent Elkies28.K28Q010.datum135.exponent Elkies28.K28Q010.datum136.exponent
    Elkies28.K28Q010.datum134.root Elkies28.K28Q010.datum135.root Elkies28.K28Q010.datum136.root
    21551 21552 21553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum134 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum134 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum135 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum135 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum136 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum136 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137259) =
      [(21551, 2), (21552, 2), (21553, 2)])

/-- Fully split scalar CSR row 137260, above 243863. -/
theorem row_137260 : ordinaryPi (FullData.A.row (137260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 243863) := ⟨Elkies28.K28Q010.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137260 : Fin 149155) 243863
    Elkies28.K28Q010.datum147.translatedRoot Elkies28.K28Q010.datum148.translatedRoot Elkies28.K28Q010.datum149.translatedRoot
    Elkies28.K28Q010.datum147.exponent Elkies28.K28Q010.datum148.exponent Elkies28.K28Q010.datum149.exponent
    Elkies28.K28Q010.datum147.root Elkies28.K28Q010.datum148.root Elkies28.K28Q010.datum149.root
    21564 21565 21566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum147 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum147 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum148 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum148 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum149 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum149 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137260) =
      [(21564, 2), (21565, 2), (21566, 2)])

/-- Fully split scalar CSR row 137261, above 244121. -/
theorem row_137261 : ordinaryPi (FullData.A.row (137261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 244121) := ⟨Elkies28.K28Q010.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137261 : Fin 149155) 244121
    Elkies28.K28Q010.datum155.translatedRoot Elkies28.K28Q010.datum156.translatedRoot Elkies28.K28Q010.datum157.translatedRoot
    Elkies28.K28Q010.datum155.exponent Elkies28.K28Q010.datum156.exponent Elkies28.K28Q010.datum157.exponent
    Elkies28.K28Q010.datum155.root Elkies28.K28Q010.datum156.root Elkies28.K28Q010.datum157.root
    21572 21573 21574
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum155 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum155 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum156 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum156 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum157 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum157 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21574, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137261) =
      [(21572, 2), (21573, 2), (21574, 2)])

/-- Fully split scalar CSR row 137262, above 244177. -/
theorem row_137262 : ordinaryPi (FullData.A.row (137262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 244177) := ⟨Elkies28.K28Q010.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137262 : Fin 149155) 244177
    Elkies28.K28Q010.datum159.translatedRoot Elkies28.K28Q010.datum160.translatedRoot Elkies28.K28Q010.datum161.translatedRoot
    Elkies28.K28Q010.datum159.exponent Elkies28.K28Q010.datum160.exponent Elkies28.K28Q010.datum161.exponent
    Elkies28.K28Q010.datum159.root Elkies28.K28Q010.datum160.root Elkies28.K28Q010.datum161.root
    21576 21577 21578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum159 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum159 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum160 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum160 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum161 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum161 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137262) =
      [(21576, 2), (21577, 2), (21578, 2)])

/-- Fully split scalar CSR row 137263, above 244247. -/
theorem row_137263 : ordinaryPi (FullData.A.row (137263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 244247) := ⟨Elkies28.K28Q010.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137263 : Fin 149155) 244247
    Elkies28.K28Q010.datum162.translatedRoot Elkies28.K28Q010.datum163.translatedRoot Elkies28.K28Q010.datum164.translatedRoot
    Elkies28.K28Q010.datum162.exponent Elkies28.K28Q010.datum163.exponent Elkies28.K28Q010.datum164.exponent
    Elkies28.K28Q010.datum162.root Elkies28.K28Q010.datum163.root Elkies28.K28Q010.datum164.root
    21579 21580 21581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum162 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum162 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum163 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum163 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum164 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum164 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137263) =
      [(21579, 2), (21580, 2), (21581, 2)])

/-- Fully split scalar CSR row 137264, above 244403. -/
theorem row_137264 : ordinaryPi (FullData.A.row (137264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 244403) := ⟨Elkies28.K28Q010.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137264 : Fin 149155) 244403
    Elkies28.K28Q010.datum174.translatedRoot Elkies28.K28Q010.datum175.translatedRoot Elkies28.K28Q010.datum176.translatedRoot
    Elkies28.K28Q010.datum174.exponent Elkies28.K28Q010.datum175.exponent Elkies28.K28Q010.datum176.exponent
    Elkies28.K28Q010.datum174.root Elkies28.K28Q010.datum175.root Elkies28.K28Q010.datum176.root
    21591 21592 21593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum174 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum174 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum175 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum175 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum176 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum176 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum176 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137264) =
      [(21591, 2), (21592, 2), (21593, 2)])

/-- Fully split scalar CSR row 137265, above 244493. -/
theorem row_137265 : ordinaryPi (FullData.A.row (137265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 244493) := ⟨Elkies28.K28Q010.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137265 : Fin 149155) 244493
    Elkies28.K28Q010.datum185.translatedRoot Elkies28.K28Q010.datum186.translatedRoot Elkies28.K28Q010.datum187.translatedRoot
    Elkies28.K28Q010.datum185.exponent Elkies28.K28Q010.datum186.exponent Elkies28.K28Q010.datum187.exponent
    Elkies28.K28Q010.datum185.root Elkies28.K28Q010.datum186.root Elkies28.K28Q010.datum187.root
    21602 21603 21604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum185 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum185 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum186 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum186 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum187 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum187 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137265) =
      [(21602, 2), (21603, 2), (21604, 2)])

/-- Fully split scalar CSR row 137266, above 244507. -/
theorem row_137266 : ordinaryPi (FullData.A.row (137266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 244507) := ⟨Elkies28.K28Q010.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137266 : Fin 149155) 244507
    Elkies28.K28Q010.datum188.translatedRoot Elkies28.K28Q010.datum189.translatedRoot Elkies28.K28Q010.datum190.translatedRoot
    Elkies28.K28Q010.datum188.exponent Elkies28.K28Q010.datum189.exponent Elkies28.K28Q010.datum190.exponent
    Elkies28.K28Q010.datum188.root Elkies28.K28Q010.datum189.root Elkies28.K28Q010.datum190.root
    21605 21606 21607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum188 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum188 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum189 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum189 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum189 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum190 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum190 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137266) =
      [(21605, 2), (21606, 2), (21607, 2)])

/-- Fully split scalar CSR row 137267, above 244691. -/
theorem row_137267 : ordinaryPi (FullData.A.row (137267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 244691) := ⟨Elkies28.K28Q010.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137267 : Fin 149155) 244691
    Elkies28.K28Q010.datum197.translatedRoot Elkies28.K28Q010.datum198.translatedRoot Elkies28.K28Q010.datum199.translatedRoot
    Elkies28.K28Q010.datum197.exponent Elkies28.K28Q010.datum198.exponent Elkies28.K28Q010.datum199.exponent
    Elkies28.K28Q010.datum197.root Elkies28.K28Q010.datum198.root Elkies28.K28Q010.datum199.root
    21614 21615 21616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum197 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum197 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum198 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum198 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum199 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum199 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137267) =
      [(21614, 2), (21615, 2), (21616, 2)])

/-- Fully split scalar CSR row 137268, above 244703. -/
theorem row_137268 : ordinaryPi (FullData.A.row (137268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 244703) := ⟨Elkies28.K28Q010.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137268 : Fin 149155) 244703
    Elkies28.K28Q010.datum200.translatedRoot Elkies28.K28Q010.datum201.translatedRoot Elkies28.K28Q010.datum202.translatedRoot
    Elkies28.K28Q010.datum200.exponent Elkies28.K28Q010.datum201.exponent Elkies28.K28Q010.datum202.exponent
    Elkies28.K28Q010.datum200.root Elkies28.K28Q010.datum201.root Elkies28.K28Q010.datum202.root
    21617 21618 21619
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum200 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum200 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum200 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum201 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum201 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum201 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum202 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum202 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21619, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137268) =
      [(21617, 2), (21618, 2), (21619, 2)])

/-- Fully split scalar CSR row 137269, above 244841. -/
theorem row_137269 : ordinaryPi (FullData.A.row (137269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 244841) := ⟨Elkies28.K28Q010.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137269 : Fin 149155) 244841
    Elkies28.K28Q010.datum210.translatedRoot Elkies28.K28Q010.datum211.translatedRoot Elkies28.K28Q010.datum212.translatedRoot
    Elkies28.K28Q010.datum210.exponent Elkies28.K28Q010.datum211.exponent Elkies28.K28Q010.datum212.exponent
    Elkies28.K28Q010.datum210.root Elkies28.K28Q010.datum211.root Elkies28.K28Q010.datum212.root
    21627 21628 21629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum210 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum210 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum210 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum211 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum211 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum211 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum212 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum212 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum212 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137269) =
      [(21627, 2), (21628, 2), (21629, 2)])

/-- Fully split scalar CSR row 137270, above 244939. -/
theorem row_137270 : ordinaryPi (FullData.A.row (137270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 244939) := ⟨Elkies28.K28Q010.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137270 : Fin 149155) 244939
    Elkies28.K28Q010.datum219.translatedRoot Elkies28.K28Q010.datum220.translatedRoot Elkies28.K28Q010.datum221.translatedRoot
    Elkies28.K28Q010.datum219.exponent Elkies28.K28Q010.datum220.exponent Elkies28.K28Q010.datum221.exponent
    Elkies28.K28Q010.datum219.root Elkies28.K28Q010.datum220.root Elkies28.K28Q010.datum221.root
    21636 21637 21638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum219 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum219 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum220 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum220 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum220 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum221 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum221 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum221 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137270) =
      [(21636, 2), (21637, 2), (21638, 2)])

/-- Fully split scalar CSR row 137271, above 244957. -/
theorem row_137271 : ordinaryPi (FullData.A.row (137271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 244957) := ⟨Elkies28.K28Q010.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137271 : Fin 149155) 244957
    Elkies28.K28Q010.datum222.translatedRoot Elkies28.K28Q010.datum223.translatedRoot Elkies28.K28Q010.datum224.translatedRoot
    Elkies28.K28Q010.datum222.exponent Elkies28.K28Q010.datum223.exponent Elkies28.K28Q010.datum224.exponent
    Elkies28.K28Q010.datum222.root Elkies28.K28Q010.datum223.root Elkies28.K28Q010.datum224.root
    21639 21640 21641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum222 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum222 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum222 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum223 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum223 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum223 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum224 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum224 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137271) =
      [(21639, 2), (21640, 2), (21641, 2)])

/-- Fully split scalar CSR row 137272, above 245071. -/
theorem row_137272 : ordinaryPi (FullData.A.row (137272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 245071) := ⟨Elkies28.K28Q010.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137272 : Fin 149155) 245071
    Elkies28.K28Q010.datum230.translatedRoot Elkies28.K28Q010.datum231.translatedRoot Elkies28.K28Q010.datum232.translatedRoot
    Elkies28.K28Q010.datum230.exponent Elkies28.K28Q010.datum231.exponent Elkies28.K28Q010.datum232.exponent
    Elkies28.K28Q010.datum230.root Elkies28.K28Q010.datum231.root Elkies28.K28Q010.datum232.root
    21647 21648 21649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum230 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum230 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum230 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum231 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum231 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum231 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum232 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum232 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum232 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137272) =
      [(21647, 2), (21648, 2), (21649, 2)])

/-- Fully split scalar CSR row 137273, above 245279. -/
theorem row_137273 : ordinaryPi (FullData.A.row (137273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 245279) := ⟨Elkies28.K28Q010.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137273 : Fin 149155) 245279
    Elkies28.K28Q010.datum243.translatedRoot Elkies28.K28Q010.datum244.translatedRoot Elkies28.K28Q010.datum245.translatedRoot
    Elkies28.K28Q010.datum243.exponent Elkies28.K28Q010.datum244.exponent Elkies28.K28Q010.datum245.exponent
    Elkies28.K28Q010.datum243.root Elkies28.K28Q010.datum244.root Elkies28.K28Q010.datum245.root
    21660 21661 21662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum243 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum243 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum243 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum244 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum244 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum244 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum245 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum245 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum245 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137273) =
      [(21660, 2), (21661, 2), (21662, 2)])

/-- Fully split scalar CSR row 137274, above 245339. -/
theorem row_137274 : ordinaryPi (FullData.A.row (137274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 245339) := ⟨Elkies28.K28Q010.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137274 : Fin 149155) 245339
    Elkies28.K28Q010.datum249.translatedRoot Elkies28.K28Q010.datum250.translatedRoot Elkies28.K28Q010.datum251.translatedRoot
    Elkies28.K28Q010.datum249.exponent Elkies28.K28Q010.datum250.exponent Elkies28.K28Q010.datum251.exponent
    Elkies28.K28Q010.datum249.root Elkies28.K28Q010.datum250.root Elkies28.K28Q010.datum251.root
    21666 21667 21668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum249 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum249 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum249 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum250 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum250 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum250 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum251 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum251 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137274) =
      [(21666, 2), (21667, 2), (21668, 2)])

/-- Fully split scalar CSR row 137275, above 245419. -/
theorem row_137275 : ordinaryPi (FullData.A.row (137275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 245419) := ⟨Elkies28.K28Q010.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137275 : Fin 149155) 245419
    Elkies28.K28Q010.datum252.translatedRoot Elkies28.K28Q010.datum253.translatedRoot Elkies28.K28Q010.datum254.translatedRoot
    Elkies28.K28Q010.datum252.exponent Elkies28.K28Q010.datum253.exponent Elkies28.K28Q010.datum254.exponent
    Elkies28.K28Q010.datum252.root Elkies28.K28Q010.datum253.root Elkies28.K28Q010.datum254.root
    21669 21670 21671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum252 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum252 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum253 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum253 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum254 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum254 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum254 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137275) =
      [(21669, 2), (21670, 2), (21671, 2)])

/-- Fully split scalar CSR row 137276, above 245527. -/
theorem row_137276 : ordinaryPi (FullData.A.row (137276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 245527) := ⟨Elkies28.K28Q010.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137276 : Fin 149155) 245527
    Elkies28.K28Q010.datum258.translatedRoot Elkies28.K28Q010.datum259.translatedRoot Elkies28.K28Q010.datum260.translatedRoot
    Elkies28.K28Q010.datum258.exponent Elkies28.K28Q010.datum259.exponent Elkies28.K28Q010.datum260.exponent
    Elkies28.K28Q010.datum258.root Elkies28.K28Q010.datum259.root Elkies28.K28Q010.datum260.root
    21675 21676 21677
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum258 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum258 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum258 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum259 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum259 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum259 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum260 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum260 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum260 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21677, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137276) =
      [(21675, 2), (21676, 2), (21677, 2)])

/-- Fully split scalar CSR row 137277, above 245593. -/
theorem row_137277 : ordinaryPi (FullData.A.row (137277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 245593) := ⟨Elkies28.K28Q010.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137277 : Fin 149155) 245593
    Elkies28.K28Q010.datum263.translatedRoot Elkies28.K28Q010.datum264.translatedRoot Elkies28.K28Q010.datum265.translatedRoot
    Elkies28.K28Q010.datum263.exponent Elkies28.K28Q010.datum264.exponent Elkies28.K28Q010.datum265.exponent
    Elkies28.K28Q010.datum263.root Elkies28.K28Q010.datum264.root Elkies28.K28Q010.datum265.root
    21680 21681 21682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum263 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum263 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum264 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum264 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum265 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum265 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137277) =
      [(21680, 2), (21681, 2), (21682, 2)])

/-- Fully split scalar CSR row 137278, above 245639. -/
theorem row_137278 : ordinaryPi (FullData.A.row (137278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 245639) := ⟨Elkies28.K28Q010.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137278 : Fin 149155) 245639
    Elkies28.K28Q010.datum269.translatedRoot Elkies28.K28Q010.datum270.translatedRoot Elkies28.K28Q010.datum271.translatedRoot
    Elkies28.K28Q010.datum269.exponent Elkies28.K28Q010.datum270.exponent Elkies28.K28Q010.datum271.exponent
    Elkies28.K28Q010.datum269.root Elkies28.K28Q010.datum270.root Elkies28.K28Q010.datum271.root
    21686 21687 21688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum269 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum269 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum269 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum270 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum270 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum270 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum271 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum271 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum271 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137278) =
      [(21686, 2), (21687, 2), (21688, 2)])

/-- Fully split scalar CSR row 137279, above 245723. -/
theorem row_137279 : ordinaryPi (FullData.A.row (137279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 245723) := ⟨Elkies28.K28Q010.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137279 : Fin 149155) 245723
    Elkies28.K28Q010.datum276.translatedRoot Elkies28.K28Q010.datum277.translatedRoot Elkies28.K28Q010.datum278.translatedRoot
    Elkies28.K28Q010.datum276.exponent Elkies28.K28Q010.datum277.exponent Elkies28.K28Q010.datum278.exponent
    Elkies28.K28Q010.datum276.root Elkies28.K28Q010.datum277.root Elkies28.K28Q010.datum278.root
    21693 21694 21695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum276 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum276 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum277 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum277 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum277 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum278 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum278 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum278 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137279) =
      [(21693, 2), (21694, 2), (21695, 2)])

/-- Fully split scalar CSR row 137280, above 245771. -/
theorem row_137280 : ordinaryPi (FullData.A.row (137280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 245771) := ⟨Elkies28.K28Q010.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137280 : Fin 149155) 245771
    Elkies28.K28Q010.datum283.translatedRoot Elkies28.K28Q010.datum284.translatedRoot Elkies28.K28Q010.datum285.translatedRoot
    Elkies28.K28Q010.datum283.exponent Elkies28.K28Q010.datum284.exponent Elkies28.K28Q010.datum285.exponent
    Elkies28.K28Q010.datum283.root Elkies28.K28Q010.datum284.root Elkies28.K28Q010.datum285.root
    21700 21701 21702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum283 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum283 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum283 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum284 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum284 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum284 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum285 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum285 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum285 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137280) =
      [(21700, 2), (21701, 2), (21702, 2)])

/-- Fully split scalar CSR row 137281, above 245863. -/
theorem row_137281 : ordinaryPi (FullData.A.row (137281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 245863) := ⟨Elkies28.K28Q010.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137281 : Fin 149155) 245863
    Elkies28.K28Q010.datum289.translatedRoot Elkies28.K28Q010.datum290.translatedRoot Elkies28.K28Q010.datum291.translatedRoot
    Elkies28.K28Q010.datum289.exponent Elkies28.K28Q010.datum290.exponent Elkies28.K28Q010.datum291.exponent
    Elkies28.K28Q010.datum289.root Elkies28.K28Q010.datum290.root Elkies28.K28Q010.datum291.root
    21706 21707 21708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum289 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum289 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum290 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum290 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum291 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum291 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137281) =
      [(21706, 2), (21707, 2), (21708, 2)])

/-- Fully split scalar CSR row 137282, above 245899. -/
theorem row_137282 : ordinaryPi (FullData.A.row (137282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 245899) := ⟨Elkies28.K28Q010.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137282 : Fin 149155) 245899
    Elkies28.K28Q010.datum293.translatedRoot Elkies28.K28Q010.datum294.translatedRoot Elkies28.K28Q010.datum295.translatedRoot
    Elkies28.K28Q010.datum293.exponent Elkies28.K28Q010.datum294.exponent Elkies28.K28Q010.datum295.exponent
    Elkies28.K28Q010.datum293.root Elkies28.K28Q010.datum294.root Elkies28.K28Q010.datum295.root
    21710 21711 21712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum293 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum293 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum293 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum294 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum294 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum294 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum295 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum295 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum295 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137282) =
      [(21710, 2), (21711, 2), (21712, 2)])

/-- Fully split scalar CSR row 137283, above 245983. -/
theorem row_137283 : ordinaryPi (FullData.A.row (137283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 245983) := ⟨Elkies28.K28Q010.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137283 : Fin 149155) 245983
    Elkies28.K28Q010.datum300.translatedRoot Elkies28.K28Q010.datum301.translatedRoot Elkies28.K28Q010.datum302.translatedRoot
    Elkies28.K28Q010.datum300.exponent Elkies28.K28Q010.datum301.exponent Elkies28.K28Q010.datum302.exponent
    Elkies28.K28Q010.datum300.root Elkies28.K28Q010.datum301.root Elkies28.K28Q010.datum302.root
    21717 21718 21719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum300 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum300 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum301 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum301 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum301 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum302 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum302 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137283) =
      [(21717, 2), (21718, 2), (21719, 2)])

/-- Fully split scalar CSR row 137284, above 246011. -/
theorem row_137284 : ordinaryPi (FullData.A.row (137284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246011) := ⟨Elkies28.K28Q010.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137284 : Fin 149155) 246011
    Elkies28.K28Q010.datum304.translatedRoot Elkies28.K28Q010.datum305.translatedRoot Elkies28.K28Q010.datum306.translatedRoot
    Elkies28.K28Q010.datum304.exponent Elkies28.K28Q010.datum305.exponent Elkies28.K28Q010.datum306.exponent
    Elkies28.K28Q010.datum304.root Elkies28.K28Q010.datum305.root Elkies28.K28Q010.datum306.root
    21721 21722 21723
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum304 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum304 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum304 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum305 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum305 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum306 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum306 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21723, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137284) =
      [(21721, 2), (21722, 2), (21723, 2)])

/-- Fully split scalar CSR row 137285, above 246073. -/
theorem row_137285 : ordinaryPi (FullData.A.row (137285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246073) := ⟨Elkies28.K28Q010.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137285 : Fin 149155) 246073
    Elkies28.K28Q010.datum308.translatedRoot Elkies28.K28Q010.datum309.translatedRoot Elkies28.K28Q010.datum310.translatedRoot
    Elkies28.K28Q010.datum308.exponent Elkies28.K28Q010.datum309.exponent Elkies28.K28Q010.datum310.exponent
    Elkies28.K28Q010.datum308.root Elkies28.K28Q010.datum309.root Elkies28.K28Q010.datum310.root
    21725 21726 21727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum308 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum308 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum308 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum309 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum309 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum309 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum310 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum310 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum310 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137285) =
      [(21725, 2), (21726, 2), (21727, 2)])

/-- Fully split scalar CSR row 137286, above 246119. -/
theorem row_137286 : ordinaryPi (FullData.A.row (137286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246119) := ⟨Elkies28.K28Q010.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137286 : Fin 149155) 246119
    Elkies28.K28Q010.datum311.translatedRoot Elkies28.K28Q010.datum312.translatedRoot Elkies28.K28Q010.datum313.translatedRoot
    Elkies28.K28Q010.datum311.exponent Elkies28.K28Q010.datum312.exponent Elkies28.K28Q010.datum313.exponent
    Elkies28.K28Q010.datum311.root Elkies28.K28Q010.datum312.root Elkies28.K28Q010.datum313.root
    21728 21729 21730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum311 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum311 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum311 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum312 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum312 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum312 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum313 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum313 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum313 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137286) =
      [(21728, 2), (21729, 2), (21730, 2)])

/-- Fully split scalar CSR row 137287, above 246277. -/
theorem row_137287 : ordinaryPi (FullData.A.row (137287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246277) := ⟨Elkies28.K28Q010.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137287 : Fin 149155) 246277
    Elkies28.K28Q010.datum326.translatedRoot Elkies28.K28Q010.datum327.translatedRoot Elkies28.K28Q010.datum328.translatedRoot
    Elkies28.K28Q010.datum326.exponent Elkies28.K28Q010.datum327.exponent Elkies28.K28Q010.datum328.exponent
    Elkies28.K28Q010.datum326.root Elkies28.K28Q010.datum327.root Elkies28.K28Q010.datum328.root
    21743 21744 21745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum326 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum326 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum326 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum327 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum327 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum327 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum328 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum328 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum328 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137287) =
      [(21743, 2), (21744, 2), (21745, 2)])

/-- Fully split scalar CSR row 137288, above 246317. -/
theorem row_137288 : ordinaryPi (FullData.A.row (137288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246317) := ⟨Elkies28.K28Q010.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137288 : Fin 149155) 246317
    Elkies28.K28Q010.datum329.translatedRoot Elkies28.K28Q010.datum330.translatedRoot Elkies28.K28Q010.datum331.translatedRoot
    Elkies28.K28Q010.datum329.exponent Elkies28.K28Q010.datum330.exponent Elkies28.K28Q010.datum331.exponent
    Elkies28.K28Q010.datum329.root Elkies28.K28Q010.datum330.root Elkies28.K28Q010.datum331.root
    21746 21747 21748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum329 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum329 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum329 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum330 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum330 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum330 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum331 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum331 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum331 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137288) =
      [(21746, 2), (21747, 2), (21748, 2)])

/-- Fully split scalar CSR row 137289, above 246349. -/
theorem row_137289 : ordinaryPi (FullData.A.row (137289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246349) := ⟨Elkies28.K28Q010.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137289 : Fin 149155) 246349
    Elkies28.K28Q010.datum334.translatedRoot Elkies28.K28Q010.datum335.translatedRoot Elkies28.K28Q010.datum336.translatedRoot
    Elkies28.K28Q010.datum334.exponent Elkies28.K28Q010.datum335.exponent Elkies28.K28Q010.datum336.exponent
    Elkies28.K28Q010.datum334.root Elkies28.K28Q010.datum335.root Elkies28.K28Q010.datum336.root
    21751 21752 21753
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum334 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum334 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum334 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum335 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum335 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum335 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum336 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum336 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum336 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21753, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137289) =
      [(21751, 2), (21752, 2), (21753, 2)])

/-- Fully split scalar CSR row 137290, above 246497. -/
theorem row_137290 : ordinaryPi (FullData.A.row (137290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246497) := ⟨Elkies28.K28Q010.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137290 : Fin 149155) 246497
    Elkies28.K28Q010.datum340.translatedRoot Elkies28.K28Q010.datum341.translatedRoot Elkies28.K28Q010.datum342.translatedRoot
    Elkies28.K28Q010.datum340.exponent Elkies28.K28Q010.datum341.exponent Elkies28.K28Q010.datum342.exponent
    Elkies28.K28Q010.datum340.root Elkies28.K28Q010.datum341.root Elkies28.K28Q010.datum342.root
    21757 21758 21759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum340 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum340 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum341 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum341 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum341 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum342 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum342 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum342 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137290) =
      [(21757, 2), (21758, 2), (21759, 2)])

/-- Fully split scalar CSR row 137291, above 246511. -/
theorem row_137291 : ordinaryPi (FullData.A.row (137291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246511) := ⟨Elkies28.K28Q010.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137291 : Fin 149155) 246511
    Elkies28.K28Q010.datum344.translatedRoot Elkies28.K28Q010.datum345.translatedRoot Elkies28.K28Q010.datum346.translatedRoot
    Elkies28.K28Q010.datum344.exponent Elkies28.K28Q010.datum345.exponent Elkies28.K28Q010.datum346.exponent
    Elkies28.K28Q010.datum344.root Elkies28.K28Q010.datum345.root Elkies28.K28Q010.datum346.root
    21761 21762 21763
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum344 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum344 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum345 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum345 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum345 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum346 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum346 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum346 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21763, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137291) =
      [(21761, 2), (21762, 2), (21763, 2)])

/-- Fully split scalar CSR row 137292, above 246557. -/
theorem row_137292 : ordinaryPi (FullData.A.row (137292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246557) := ⟨Elkies28.K28Q010.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137292 : Fin 149155) 246557
    Elkies28.K28Q010.datum349.translatedRoot Elkies28.K28Q010.datum350.translatedRoot Elkies28.K28Q010.datum351.translatedRoot
    Elkies28.K28Q010.datum349.exponent Elkies28.K28Q010.datum350.exponent Elkies28.K28Q010.datum351.exponent
    Elkies28.K28Q010.datum349.root Elkies28.K28Q010.datum350.root Elkies28.K28Q010.datum351.root
    21766 21767 21768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum349 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum349 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum349 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum350 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum350 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum350 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum351 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum351 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum351 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137292) =
      [(21766, 2), (21767, 2), (21768, 2)])

/-- Fully split scalar CSR row 137293, above 246577. -/
theorem row_137293 : ordinaryPi (FullData.A.row (137293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246577) := ⟨Elkies28.K28Q010.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137293 : Fin 149155) 246577
    Elkies28.K28Q010.datum353.translatedRoot Elkies28.K28Q010.datum354.translatedRoot Elkies28.K28Q010.datum355.translatedRoot
    Elkies28.K28Q010.datum353.exponent Elkies28.K28Q010.datum354.exponent Elkies28.K28Q010.datum355.exponent
    Elkies28.K28Q010.datum353.root Elkies28.K28Q010.datum354.root Elkies28.K28Q010.datum355.root
    21770 21771 21772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum353 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum353 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum353 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum354 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum354 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum354 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum355 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum355 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum355 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137293) =
      [(21770, 2), (21771, 2), (21772, 2)])

/-- Fully split scalar CSR row 137294, above 246689. -/
theorem row_137294 : ordinaryPi (FullData.A.row (137294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246689) := ⟨Elkies28.K28Q010.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137294 : Fin 149155) 246689
    Elkies28.K28Q010.datum358.translatedRoot Elkies28.K28Q010.datum359.translatedRoot Elkies28.K28Q010.datum360.translatedRoot
    Elkies28.K28Q010.datum358.exponent Elkies28.K28Q010.datum359.exponent Elkies28.K28Q010.datum360.exponent
    Elkies28.K28Q010.datum358.root Elkies28.K28Q010.datum359.root Elkies28.K28Q010.datum360.root
    21775 21776 21777
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum358 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum358 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum358 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum359 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum359 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum359 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum360 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum360 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum360 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21777, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137294) =
      [(21775, 2), (21776, 2), (21777, 2)])

/-- Fully split scalar CSR row 137295, above 246793. -/
theorem row_137295 : ordinaryPi (FullData.A.row (137295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246793) := ⟨Elkies28.K28Q010.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137295 : Fin 149155) 246793
    Elkies28.K28Q010.datum365.translatedRoot Elkies28.K28Q010.datum366.translatedRoot Elkies28.K28Q010.datum367.translatedRoot
    Elkies28.K28Q010.datum365.exponent Elkies28.K28Q010.datum366.exponent Elkies28.K28Q010.datum367.exponent
    Elkies28.K28Q010.datum365.root Elkies28.K28Q010.datum366.root Elkies28.K28Q010.datum367.root
    21782 21783 21784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum365 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum365 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum365 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum366 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum366 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum366 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum367 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum367 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum367 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137295) =
      [(21782, 2), (21783, 2), (21784, 2)])

/-- Fully split scalar CSR row 137296, above 246809. -/
theorem row_137296 : ordinaryPi (FullData.A.row (137296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246809) := ⟨Elkies28.K28Q010.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137296 : Fin 149155) 246809
    Elkies28.K28Q010.datum369.translatedRoot Elkies28.K28Q010.datum370.translatedRoot Elkies28.K28Q010.datum371.translatedRoot
    Elkies28.K28Q010.datum369.exponent Elkies28.K28Q010.datum370.exponent Elkies28.K28Q010.datum371.exponent
    Elkies28.K28Q010.datum369.root Elkies28.K28Q010.datum370.root Elkies28.K28Q010.datum371.root
    21786 21787 21788
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum369 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum369 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum369 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum370 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum370 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum370 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum371 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum371 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum371 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21788, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137296) =
      [(21786, 2), (21787, 2), (21788, 2)])

/-- Fully split scalar CSR row 137297, above 246923. -/
theorem row_137297 : ordinaryPi (FullData.A.row (137297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246923) := ⟨Elkies28.K28Q010.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137297 : Fin 149155) 246923
    Elkies28.K28Q010.datum378.translatedRoot Elkies28.K28Q010.datum379.translatedRoot Elkies28.K28Q010.datum380.translatedRoot
    Elkies28.K28Q010.datum378.exponent Elkies28.K28Q010.datum379.exponent Elkies28.K28Q010.datum380.exponent
    Elkies28.K28Q010.datum378.root Elkies28.K28Q010.datum379.root Elkies28.K28Q010.datum380.root
    21795 21796 21797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum378 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum378 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum378 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum379 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum379 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum379 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum380 ∈ Elkies28.K28C108.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum380 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum380 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137297) =
      [(21795, 2), (21796, 2), (21797, 2)])

/-- Fully split scalar CSR row 137298, above 246947. -/
theorem row_137298 : ordinaryPi (FullData.A.row (137298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246947) := ⟨Elkies28.K28Q010.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137298 : Fin 149155) 246947
    Elkies28.K28Q010.datum384.translatedRoot Elkies28.K28Q010.datum385.translatedRoot Elkies28.K28Q010.datum386.translatedRoot
    Elkies28.K28Q010.datum384.exponent Elkies28.K28Q010.datum385.exponent Elkies28.K28Q010.datum386.exponent
    Elkies28.K28Q010.datum384.root Elkies28.K28Q010.datum385.root Elkies28.K28Q010.datum386.root
    21801 21802 21803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum384 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum384 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum384 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum385 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum385 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum385 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum386 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum386 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum386 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137298) =
      [(21801, 2), (21802, 2), (21803, 2)])

/-- Fully split scalar CSR row 137299, above 246979. -/
theorem row_137299 : ordinaryPi (FullData.A.row (137299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 246979) := ⟨Elkies28.K28Q010.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137299 : Fin 149155) 246979
    Elkies28.K28Q010.datum388.translatedRoot Elkies28.K28Q010.datum389.translatedRoot Elkies28.K28Q010.datum390.translatedRoot
    Elkies28.K28Q010.datum388.exponent Elkies28.K28Q010.datum389.exponent Elkies28.K28Q010.datum390.exponent
    Elkies28.K28Q010.datum388.root Elkies28.K28Q010.datum389.root Elkies28.K28Q010.datum390.root
    21805 21806 21807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum388 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum388 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum388 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum389 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum389 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum389 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum390 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum390 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum390 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137299) =
      [(21805, 2), (21806, 2), (21807, 2)])

/-- Fully split scalar CSR row 137300, above 247007. -/
theorem row_137300 : ordinaryPi (FullData.A.row (137300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247007) := ⟨Elkies28.K28Q010.datum392.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137300 : Fin 149155) 247007
    Elkies28.K28Q010.datum392.translatedRoot Elkies28.K28Q010.datum393.translatedRoot Elkies28.K28Q010.datum394.translatedRoot
    Elkies28.K28Q010.datum392.exponent Elkies28.K28Q010.datum393.exponent Elkies28.K28Q010.datum394.exponent
    Elkies28.K28Q010.datum392.root Elkies28.K28Q010.datum393.root Elkies28.K28Q010.datum394.root
    21809 21810 21811
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum392 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum392 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum392 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum393 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum393 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum393 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum394 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum394 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum394 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21811, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137300) =
      [(21809, 2), (21810, 2), (21811, 2)])

/-- Fully split scalar CSR row 137301, above 247067. -/
theorem row_137301 : ordinaryPi (FullData.A.row (137301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247067) := ⟨Elkies28.K28Q010.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137301 : Fin 149155) 247067
    Elkies28.K28Q010.datum396.translatedRoot Elkies28.K28Q010.datum397.translatedRoot Elkies28.K28Q010.datum398.translatedRoot
    Elkies28.K28Q010.datum396.exponent Elkies28.K28Q010.datum397.exponent Elkies28.K28Q010.datum398.exponent
    Elkies28.K28Q010.datum396.root Elkies28.K28Q010.datum397.root Elkies28.K28Q010.datum398.root
    21813 21814 21815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum396 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum396 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum396 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum397 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum397 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum397 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum398 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum398 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum398 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137301) =
      [(21813, 2), (21814, 2), (21815, 2)])

/-- Fully split scalar CSR row 137302, above 247069. -/
theorem row_137302 : ordinaryPi (FullData.A.row (137302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247069) := ⟨Elkies28.K28Q010.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137302 : Fin 149155) 247069
    Elkies28.K28Q010.datum399.translatedRoot Elkies28.K28Q011.datum000.translatedRoot Elkies28.K28Q011.datum001.translatedRoot
    Elkies28.K28Q010.datum399.exponent Elkies28.K28Q011.datum000.exponent Elkies28.K28Q011.datum001.exponent
    Elkies28.K28Q010.datum399.root Elkies28.K28Q011.datum000.root Elkies28.K28Q011.datum001.root
    21816 21817 21818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum399 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum399 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum399 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum000 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum000 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum001 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum001 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137302) =
      [(21816, 2), (21817, 2), (21818, 2)])

/-- Fully split scalar CSR row 137303, above 247099. -/
theorem row_137303 : ordinaryPi (FullData.A.row (137303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247099) := ⟨Elkies28.K28Q011.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137303 : Fin 149155) 247099
    Elkies28.K28Q011.datum003.translatedRoot Elkies28.K28Q011.datum004.translatedRoot Elkies28.K28Q011.datum005.translatedRoot
    Elkies28.K28Q011.datum003.exponent Elkies28.K28Q011.datum004.exponent Elkies28.K28Q011.datum005.exponent
    Elkies28.K28Q011.datum003.root Elkies28.K28Q011.datum004.root Elkies28.K28Q011.datum005.root
    21820 21821 21822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum003 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum003 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum004 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum004 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum005 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum005 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137303) =
      [(21820, 2), (21821, 2), (21822, 2)])

/-- Fully split scalar CSR row 137304, above 247141. -/
theorem row_137304 : ordinaryPi (FullData.A.row (137304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247141) := ⟨Elkies28.K28Q011.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137304 : Fin 149155) 247141
    Elkies28.K28Q011.datum006.translatedRoot Elkies28.K28Q011.datum007.translatedRoot Elkies28.K28Q011.datum008.translatedRoot
    Elkies28.K28Q011.datum006.exponent Elkies28.K28Q011.datum007.exponent Elkies28.K28Q011.datum008.exponent
    Elkies28.K28Q011.datum006.root Elkies28.K28Q011.datum007.root Elkies28.K28Q011.datum008.root
    21823 21824 21825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum006 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum006 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum007 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum007 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum008 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum008 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137304) =
      [(21823, 2), (21824, 2), (21825, 2)])

/-- Fully split scalar CSR row 137305, above 247183. -/
theorem row_137305 : ordinaryPi (FullData.A.row (137305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247183) := ⟨Elkies28.K28Q011.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137305 : Fin 149155) 247183
    Elkies28.K28Q011.datum009.translatedRoot Elkies28.K28Q011.datum010.translatedRoot Elkies28.K28Q011.datum011.translatedRoot
    Elkies28.K28Q011.datum009.exponent Elkies28.K28Q011.datum010.exponent Elkies28.K28Q011.datum011.exponent
    Elkies28.K28Q011.datum009.root Elkies28.K28Q011.datum010.root Elkies28.K28Q011.datum011.root
    21826 21827 21828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum009 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum009 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum010 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum010 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum011 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum011 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137305) =
      [(21826, 2), (21827, 2), (21828, 2)])

/-- Fully split scalar CSR row 137306, above 247193. -/
theorem row_137306 : ordinaryPi (FullData.A.row (137306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247193) := ⟨Elkies28.K28Q011.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137306 : Fin 149155) 247193
    Elkies28.K28Q011.datum012.translatedRoot Elkies28.K28Q011.datum013.translatedRoot Elkies28.K28Q011.datum014.translatedRoot
    Elkies28.K28Q011.datum012.exponent Elkies28.K28Q011.datum013.exponent Elkies28.K28Q011.datum014.exponent
    Elkies28.K28Q011.datum012.root Elkies28.K28Q011.datum013.root Elkies28.K28Q011.datum014.root
    21829 21830 21831
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum012 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum012 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum013 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum013 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum014 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum014 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21831, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137306) =
      [(21829, 2), (21830, 2), (21831, 2)])

/-- Fully split scalar CSR row 137307, above 247439. -/
theorem row_137307 : ordinaryPi (FullData.A.row (137307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247439) := ⟨Elkies28.K28Q011.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137307 : Fin 149155) 247439
    Elkies28.K28Q011.datum023.translatedRoot Elkies28.K28Q011.datum024.translatedRoot Elkies28.K28Q011.datum025.translatedRoot
    Elkies28.K28Q011.datum023.exponent Elkies28.K28Q011.datum024.exponent Elkies28.K28Q011.datum025.exponent
    Elkies28.K28Q011.datum023.root Elkies28.K28Q011.datum024.root Elkies28.K28Q011.datum025.root
    21840 21841 21842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum023 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum023 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum024 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum024 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum025 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum025 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137307) =
      [(21840, 2), (21841, 2), (21842, 2)])

/-- Fully split scalar CSR row 137308, above 247463. -/
theorem row_137308 : ordinaryPi (FullData.A.row (137308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247463) := ⟨Elkies28.K28Q011.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137308 : Fin 149155) 247463
    Elkies28.K28Q011.datum026.translatedRoot Elkies28.K28Q011.datum027.translatedRoot Elkies28.K28Q011.datum028.translatedRoot
    Elkies28.K28Q011.datum026.exponent Elkies28.K28Q011.datum027.exponent Elkies28.K28Q011.datum028.exponent
    Elkies28.K28Q011.datum026.root Elkies28.K28Q011.datum027.root Elkies28.K28Q011.datum028.root
    21843 21844 21845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum026 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum026 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum027 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum027 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum028 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum028 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137308) =
      [(21843, 2), (21844, 2), (21845, 2)])

/-- Fully split scalar CSR row 137309, above 247613. -/
theorem row_137309 : ordinaryPi (FullData.A.row (137309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247613) := ⟨Elkies28.K28Q011.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137309 : Fin 149155) 247613
    Elkies28.K28Q011.datum041.translatedRoot Elkies28.K28Q011.datum042.translatedRoot Elkies28.K28Q011.datum043.translatedRoot
    Elkies28.K28Q011.datum041.exponent Elkies28.K28Q011.datum042.exponent Elkies28.K28Q011.datum043.exponent
    Elkies28.K28Q011.datum041.root Elkies28.K28Q011.datum042.root Elkies28.K28Q011.datum043.root
    21858 21859 21860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum041 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum041 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum042 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum042 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum043 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum043 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137309) =
      [(21858, 2), (21859, 2), (21860, 2)])

/-- Fully split scalar CSR row 137310, above 247633. -/
theorem row_137310 : ordinaryPi (FullData.A.row (137310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247633) := ⟨Elkies28.K28Q011.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137310 : Fin 149155) 247633
    Elkies28.K28Q011.datum044.translatedRoot Elkies28.K28Q011.datum045.translatedRoot Elkies28.K28Q011.datum046.translatedRoot
    Elkies28.K28Q011.datum044.exponent Elkies28.K28Q011.datum045.exponent Elkies28.K28Q011.datum046.exponent
    Elkies28.K28Q011.datum044.root Elkies28.K28Q011.datum045.root Elkies28.K28Q011.datum046.root
    21861 21862 21863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum044 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum044 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum045 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum045 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum046 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum046 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137310) =
      [(21861, 2), (21862, 2), (21863, 2)])

/-- Fully split scalar CSR row 137311, above 247717. -/
theorem row_137311 : ordinaryPi (FullData.A.row (137311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247717) := ⟨Elkies28.K28Q011.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137311 : Fin 149155) 247717
    Elkies28.K28Q011.datum052.translatedRoot Elkies28.K28Q011.datum053.translatedRoot Elkies28.K28Q011.datum054.translatedRoot
    Elkies28.K28Q011.datum052.exponent Elkies28.K28Q011.datum053.exponent Elkies28.K28Q011.datum054.exponent
    Elkies28.K28Q011.datum052.root Elkies28.K28Q011.datum053.root Elkies28.K28Q011.datum054.root
    21869 21870 21871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum052 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum052 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum052 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum053 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum053 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum054 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum054 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137311) =
      [(21869, 2), (21870, 2), (21871, 2)])

/-- Fully split scalar CSR row 137312, above 247771. -/
theorem row_137312 : ordinaryPi (FullData.A.row (137312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247771) := ⟨Elkies28.K28Q011.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137312 : Fin 149155) 247771
    Elkies28.K28Q011.datum058.translatedRoot Elkies28.K28Q011.datum059.translatedRoot Elkies28.K28Q011.datum060.translatedRoot
    Elkies28.K28Q011.datum058.exponent Elkies28.K28Q011.datum059.exponent Elkies28.K28Q011.datum060.exponent
    Elkies28.K28Q011.datum058.root Elkies28.K28Q011.datum059.root Elkies28.K28Q011.datum060.root
    21875 21876 21877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum058 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum058 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum059 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum059 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum060 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum060 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137312) =
      [(21875, 2), (21876, 2), (21877, 2)])

/-- Fully split scalar CSR row 137313, above 247879. -/
theorem row_137313 : ordinaryPi (FullData.A.row (137313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247879) := ⟨Elkies28.K28Q011.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137313 : Fin 149155) 247879
    Elkies28.K28Q011.datum067.translatedRoot Elkies28.K28Q011.datum068.translatedRoot Elkies28.K28Q011.datum069.translatedRoot
    Elkies28.K28Q011.datum067.exponent Elkies28.K28Q011.datum068.exponent Elkies28.K28Q011.datum069.exponent
    Elkies28.K28Q011.datum067.root Elkies28.K28Q011.datum068.root Elkies28.K28Q011.datum069.root
    21884 21885 21886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum067 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum067 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum068 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum068 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum069 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum069 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137313) =
      [(21884, 2), (21885, 2), (21886, 2)])

/-- Fully split scalar CSR row 137314, above 247889. -/
theorem row_137314 : ordinaryPi (FullData.A.row (137314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247889) := ⟨Elkies28.K28Q011.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137314 : Fin 149155) 247889
    Elkies28.K28Q011.datum070.translatedRoot Elkies28.K28Q011.datum071.translatedRoot Elkies28.K28Q011.datum072.translatedRoot
    Elkies28.K28Q011.datum070.exponent Elkies28.K28Q011.datum071.exponent Elkies28.K28Q011.datum072.exponent
    Elkies28.K28Q011.datum070.root Elkies28.K28Q011.datum071.root Elkies28.K28Q011.datum072.root
    21887 21888 21889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum070 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum070 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum071 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum071 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum072 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum072 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137314) =
      [(21887, 2), (21888, 2), (21889, 2)])

/-- Fully split scalar CSR row 137315, above 247901. -/
theorem row_137315 : ordinaryPi (FullData.A.row (137315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247901) := ⟨Elkies28.K28Q011.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137315 : Fin 149155) 247901
    Elkies28.K28Q011.datum073.translatedRoot Elkies28.K28Q011.datum074.translatedRoot Elkies28.K28Q011.datum075.translatedRoot
    Elkies28.K28Q011.datum073.exponent Elkies28.K28Q011.datum074.exponent Elkies28.K28Q011.datum075.exponent
    Elkies28.K28Q011.datum073.root Elkies28.K28Q011.datum074.root Elkies28.K28Q011.datum075.root
    21890 21891 21892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum073 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum073 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum074 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum074 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum075 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum075 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137315) =
      [(21890, 2), (21891, 2), (21892, 2)])

/-- Fully split scalar CSR row 137316, above 247939. -/
theorem row_137316 : ordinaryPi (FullData.A.row (137316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247939) := ⟨Elkies28.K28Q011.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137316 : Fin 149155) 247939
    Elkies28.K28Q011.datum077.translatedRoot Elkies28.K28Q011.datum078.translatedRoot Elkies28.K28Q011.datum079.translatedRoot
    Elkies28.K28Q011.datum077.exponent Elkies28.K28Q011.datum078.exponent Elkies28.K28Q011.datum079.exponent
    Elkies28.K28Q011.datum077.root Elkies28.K28Q011.datum078.root Elkies28.K28Q011.datum079.root
    21894 21895 21896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum077 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum077 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum077 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum078 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum078 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum079 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum079 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137316) =
      [(21894, 2), (21895, 2), (21896, 2)])

/-- Fully split scalar CSR row 137317, above 247991. -/
theorem row_137317 : ordinaryPi (FullData.A.row (137317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 247991) := ⟨Elkies28.K28Q011.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137317 : Fin 149155) 247991
    Elkies28.K28Q011.datum082.translatedRoot Elkies28.K28Q011.datum083.translatedRoot Elkies28.K28Q011.datum084.translatedRoot
    Elkies28.K28Q011.datum082.exponent Elkies28.K28Q011.datum083.exponent Elkies28.K28Q011.datum084.exponent
    Elkies28.K28Q011.datum082.root Elkies28.K28Q011.datum083.root Elkies28.K28Q011.datum084.root
    21899 21900 21901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum082 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum082 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum083 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum083 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum084 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum084 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137317) =
      [(21899, 2), (21900, 2), (21901, 2)])

/-- Fully split scalar CSR row 137318, above 248099. -/
theorem row_137318 : ordinaryPi (FullData.A.row (137318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248099) := ⟨Elkies28.K28Q011.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137318 : Fin 149155) 248099
    Elkies28.K28Q011.datum091.translatedRoot Elkies28.K28Q011.datum092.translatedRoot Elkies28.K28Q011.datum093.translatedRoot
    Elkies28.K28Q011.datum091.exponent Elkies28.K28Q011.datum092.exponent Elkies28.K28Q011.datum093.exponent
    Elkies28.K28Q011.datum091.root Elkies28.K28Q011.datum092.root Elkies28.K28Q011.datum093.root
    21908 21909 21910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum091 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum091 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum092 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum092 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum093 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum093 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137318) =
      [(21908, 2), (21909, 2), (21910, 2)])

/-- Fully split scalar CSR row 137319, above 248141. -/
theorem row_137319 : ordinaryPi (FullData.A.row (137319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248141) := ⟨Elkies28.K28Q011.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137319 : Fin 149155) 248141
    Elkies28.K28Q011.datum096.translatedRoot Elkies28.K28Q011.datum097.translatedRoot Elkies28.K28Q011.datum098.translatedRoot
    Elkies28.K28Q011.datum096.exponent Elkies28.K28Q011.datum097.exponent Elkies28.K28Q011.datum098.exponent
    Elkies28.K28Q011.datum096.root Elkies28.K28Q011.datum097.root Elkies28.K28Q011.datum098.root
    21913 21914 21915
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum096 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum096 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum097 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum097 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum098 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum098 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21915, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137319) =
      [(21913, 2), (21914, 2), (21915, 2)])

/-- Fully split scalar CSR row 137320, above 248177. -/
theorem row_137320 : ordinaryPi (FullData.A.row (137320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248177) := ⟨Elkies28.K28Q011.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137320 : Fin 149155) 248177
    Elkies28.K28Q011.datum101.translatedRoot Elkies28.K28Q011.datum102.translatedRoot Elkies28.K28Q011.datum103.translatedRoot
    Elkies28.K28Q011.datum101.exponent Elkies28.K28Q011.datum102.exponent Elkies28.K28Q011.datum103.exponent
    Elkies28.K28Q011.datum101.root Elkies28.K28Q011.datum102.root Elkies28.K28Q011.datum103.root
    21918 21919 21920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum101 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum101 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum102 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum102 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum103 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum103 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137320) =
      [(21918, 2), (21919, 2), (21920, 2)])

/-- Fully split scalar CSR row 137321, above 248179. -/
theorem row_137321 : ordinaryPi (FullData.A.row (137321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248179) := ⟨Elkies28.K28Q011.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137321 : Fin 149155) 248179
    Elkies28.K28Q011.datum104.translatedRoot Elkies28.K28Q011.datum105.translatedRoot Elkies28.K28Q011.datum106.translatedRoot
    Elkies28.K28Q011.datum104.exponent Elkies28.K28Q011.datum105.exponent Elkies28.K28Q011.datum106.exponent
    Elkies28.K28Q011.datum104.root Elkies28.K28Q011.datum105.root Elkies28.K28Q011.datum106.root
    21921 21922 21923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum104 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum104 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum105 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum105 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum106 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum106 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137321) =
      [(21921, 2), (21922, 2), (21923, 2)])

/-- Fully split scalar CSR row 137322, above 248189. -/
theorem row_137322 : ordinaryPi (FullData.A.row (137322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248189) := ⟨Elkies28.K28Q011.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137322 : Fin 149155) 248189
    Elkies28.K28Q011.datum107.translatedRoot Elkies28.K28Q011.datum108.translatedRoot Elkies28.K28Q011.datum109.translatedRoot
    Elkies28.K28Q011.datum107.exponent Elkies28.K28Q011.datum108.exponent Elkies28.K28Q011.datum109.exponent
    Elkies28.K28Q011.datum107.root Elkies28.K28Q011.datum108.root Elkies28.K28Q011.datum109.root
    21924 21925 21926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum107 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum107 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum108 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum108 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum109 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum109 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137322) =
      [(21924, 2), (21925, 2), (21926, 2)])

/-- Fully split scalar CSR row 137323, above 248447. -/
theorem row_137323 : ordinaryPi (FullData.A.row (137323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248447) := ⟨Elkies28.K28Q011.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137323 : Fin 149155) 248447
    Elkies28.K28Q011.datum122.translatedRoot Elkies28.K28Q011.datum123.translatedRoot Elkies28.K28Q011.datum124.translatedRoot
    Elkies28.K28Q011.datum122.exponent Elkies28.K28Q011.datum123.exponent Elkies28.K28Q011.datum124.exponent
    Elkies28.K28Q011.datum122.root Elkies28.K28Q011.datum123.root Elkies28.K28Q011.datum124.root
    21939 21940 21941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum122 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum122 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum122 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum123 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum123 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum123 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum124 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum124 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137323) =
      [(21939, 2), (21940, 2), (21941, 2)])

/-- Fully split scalar CSR row 137324, above 248543. -/
theorem row_137324 : ordinaryPi (FullData.A.row (137324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248543) := ⟨Elkies28.K28Q011.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137324 : Fin 149155) 248543
    Elkies28.K28Q011.datum129.translatedRoot Elkies28.K28Q011.datum130.translatedRoot Elkies28.K28Q011.datum131.translatedRoot
    Elkies28.K28Q011.datum129.exponent Elkies28.K28Q011.datum130.exponent Elkies28.K28Q011.datum131.exponent
    Elkies28.K28Q011.datum129.root Elkies28.K28Q011.datum130.root Elkies28.K28Q011.datum131.root
    21946 21947 21948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum129 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum129 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum130 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum130 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum131 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum131 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137324) =
      [(21946, 2), (21947, 2), (21948, 2)])

/-- Fully split scalar CSR row 137325, above 248593. -/
theorem row_137325 : ordinaryPi (FullData.A.row (137325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248593) := ⟨Elkies28.K28Q011.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137325 : Fin 149155) 248593
    Elkies28.K28Q011.datum135.translatedRoot Elkies28.K28Q011.datum136.translatedRoot Elkies28.K28Q011.datum137.translatedRoot
    Elkies28.K28Q011.datum135.exponent Elkies28.K28Q011.datum136.exponent Elkies28.K28Q011.datum137.exponent
    Elkies28.K28Q011.datum135.root Elkies28.K28Q011.datum136.root Elkies28.K28Q011.datum137.root
    21952 21953 21954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum135 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum135 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum136 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum136 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum137 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum137 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137325) =
      [(21952, 2), (21953, 2), (21954, 2)])

/-- Fully split scalar CSR row 137326, above 248597. -/
theorem row_137326 : ordinaryPi (FullData.A.row (137326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248597) := ⟨Elkies28.K28Q011.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137326 : Fin 149155) 248597
    Elkies28.K28Q011.datum138.translatedRoot Elkies28.K28Q011.datum139.translatedRoot Elkies28.K28Q011.datum140.translatedRoot
    Elkies28.K28Q011.datum138.exponent Elkies28.K28Q011.datum139.exponent Elkies28.K28Q011.datum140.exponent
    Elkies28.K28Q011.datum138.root Elkies28.K28Q011.datum139.root Elkies28.K28Q011.datum140.root
    21955 21956 21957
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum138 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum138 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum139 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum139 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum140 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum140 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21957, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137326) =
      [(21955, 2), (21956, 2), (21957, 2)])

/-- Fully split scalar CSR row 137327, above 248719. -/
theorem row_137327 : ordinaryPi (FullData.A.row (137327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248719) := ⟨Elkies28.K28Q011.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137327 : Fin 149155) 248719
    Elkies28.K28Q011.datum147.translatedRoot Elkies28.K28Q011.datum148.translatedRoot Elkies28.K28Q011.datum149.translatedRoot
    Elkies28.K28Q011.datum147.exponent Elkies28.K28Q011.datum148.exponent Elkies28.K28Q011.datum149.exponent
    Elkies28.K28Q011.datum147.root Elkies28.K28Q011.datum148.root Elkies28.K28Q011.datum149.root
    21964 21965 21966
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum147 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum147 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum148 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum148 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum149 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum149 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21966, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137327) =
      [(21964, 2), (21965, 2), (21966, 2)])

/-- Fully split scalar CSR row 137328, above 248789. -/
theorem row_137328 : ordinaryPi (FullData.A.row (137328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248789) := ⟨Elkies28.K28Q011.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137328 : Fin 149155) 248789
    Elkies28.K28Q011.datum154.translatedRoot Elkies28.K28Q011.datum155.translatedRoot Elkies28.K28Q011.datum156.translatedRoot
    Elkies28.K28Q011.datum154.exponent Elkies28.K28Q011.datum155.exponent Elkies28.K28Q011.datum156.exponent
    Elkies28.K28Q011.datum154.root Elkies28.K28Q011.datum155.root Elkies28.K28Q011.datum156.root
    21971 21972 21973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum154 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum154 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum155 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum155 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum156 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum156 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137328) =
      [(21971, 2), (21972, 2), (21973, 2)])

/-- Fully split scalar CSR row 137329, above 248797. -/
theorem row_137329 : ordinaryPi (FullData.A.row (137329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248797) := ⟨Elkies28.K28Q011.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137329 : Fin 149155) 248797
    Elkies28.K28Q011.datum157.translatedRoot Elkies28.K28Q011.datum158.translatedRoot Elkies28.K28Q011.datum159.translatedRoot
    Elkies28.K28Q011.datum157.exponent Elkies28.K28Q011.datum158.exponent Elkies28.K28Q011.datum159.exponent
    Elkies28.K28Q011.datum157.root Elkies28.K28Q011.datum158.root Elkies28.K28Q011.datum159.root
    21974 21975 21976
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum157 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum157 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum158 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum158 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum159 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum159 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21976, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137329) =
      [(21974, 2), (21975, 2), (21976, 2)])

/-- Fully split scalar CSR row 137330, above 248903. -/
theorem row_137330 : ordinaryPi (FullData.A.row (137330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248903) := ⟨Elkies28.K28Q011.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137330 : Fin 149155) 248903
    Elkies28.K28Q011.datum167.translatedRoot Elkies28.K28Q011.datum168.translatedRoot Elkies28.K28Q011.datum169.translatedRoot
    Elkies28.K28Q011.datum167.exponent Elkies28.K28Q011.datum168.exponent Elkies28.K28Q011.datum169.exponent
    Elkies28.K28Q011.datum167.root Elkies28.K28Q011.datum168.root Elkies28.K28Q011.datum169.root
    21984 21985 21986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum167 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum167 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum168 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum168 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum169 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum169 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137330) =
      [(21984, 2), (21985, 2), (21986, 2)])

/-- Fully split scalar CSR row 137331, above 248987. -/
theorem row_137331 : ordinaryPi (FullData.A.row (137331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 248987) := ⟨Elkies28.K28Q011.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137331 : Fin 149155) 248987
    Elkies28.K28Q011.datum171.translatedRoot Elkies28.K28Q011.datum172.translatedRoot Elkies28.K28Q011.datum173.translatedRoot
    Elkies28.K28Q011.datum171.exponent Elkies28.K28Q011.datum172.exponent Elkies28.K28Q011.datum173.exponent
    Elkies28.K28Q011.datum171.root Elkies28.K28Q011.datum172.root Elkies28.K28Q011.datum173.root
    21988 21989 21990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum171 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum171 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum172 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum172 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum173 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum173 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137331) =
      [(21988, 2), (21989, 2), (21990, 2)])

/-- Fully split scalar CSR row 137332, above 249089. -/
theorem row_137332 : ordinaryPi (FullData.A.row (137332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249089) := ⟨Elkies28.K28Q011.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137332 : Fin 149155) 249089
    Elkies28.K28Q011.datum176.translatedRoot Elkies28.K28Q011.datum177.translatedRoot Elkies28.K28Q011.datum178.translatedRoot
    Elkies28.K28Q011.datum176.exponent Elkies28.K28Q011.datum177.exponent Elkies28.K28Q011.datum178.exponent
    Elkies28.K28Q011.datum176.root Elkies28.K28Q011.datum177.root Elkies28.K28Q011.datum178.root
    21993 21994 21995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum176 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum176 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum176 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum177 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum177 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum177 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum178 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum178 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum178 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137332) =
      [(21993, 2), (21994, 2), (21995, 2)])

/-- Fully split scalar CSR row 137333, above 249181. -/
theorem row_137333 : ordinaryPi (FullData.A.row (137333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249181) := ⟨Elkies28.K28Q011.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137333 : Fin 149155) 249181
    Elkies28.K28Q011.datum181.translatedRoot Elkies28.K28Q011.datum182.translatedRoot Elkies28.K28Q011.datum183.translatedRoot
    Elkies28.K28Q011.datum181.exponent Elkies28.K28Q011.datum182.exponent Elkies28.K28Q011.datum183.exponent
    Elkies28.K28Q011.datum181.root Elkies28.K28Q011.datum182.root Elkies28.K28Q011.datum183.root
    21998 21999 22000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum181 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum181 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum182 ∈ Elkies28.K28C109.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum182 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum183 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum183 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137333) =
      [(21998, 2), (21999, 2), (22000, 2)])

/-- Fully split scalar CSR row 137334, above 249217. -/
theorem row_137334 : ordinaryPi (FullData.A.row (137334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249217) := ⟨Elkies28.K28Q011.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137334 : Fin 149155) 249217
    Elkies28.K28Q011.datum187.translatedRoot Elkies28.K28Q011.datum188.translatedRoot Elkies28.K28Q011.datum189.translatedRoot
    Elkies28.K28Q011.datum187.exponent Elkies28.K28Q011.datum188.exponent Elkies28.K28Q011.datum189.exponent
    Elkies28.K28Q011.datum187.root Elkies28.K28Q011.datum188.root Elkies28.K28Q011.datum189.root
    22004 22005 22006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum187 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum187 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum188 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum188 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum189 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum189 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum189 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137334) =
      [(22004, 2), (22005, 2), (22006, 2)])

/-- Fully split scalar CSR row 137335, above 249257. -/
theorem row_137335 : ordinaryPi (FullData.A.row (137335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249257) := ⟨Elkies28.K28Q011.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137335 : Fin 149155) 249257
    Elkies28.K28Q011.datum192.translatedRoot Elkies28.K28Q011.datum193.translatedRoot Elkies28.K28Q011.datum194.translatedRoot
    Elkies28.K28Q011.datum192.exponent Elkies28.K28Q011.datum193.exponent Elkies28.K28Q011.datum194.exponent
    Elkies28.K28Q011.datum192.root Elkies28.K28Q011.datum193.root Elkies28.K28Q011.datum194.root
    22009 22010 22011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum192 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum192 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum193 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum193 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum194 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum194 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137335) =
      [(22009, 2), (22010, 2), (22011, 2)])

/-- Fully split scalar CSR row 137336, above 249427. -/
theorem row_137336 : ordinaryPi (FullData.A.row (137336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249427) := ⟨Elkies28.K28Q011.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137336 : Fin 149155) 249427
    Elkies28.K28Q011.datum202.translatedRoot Elkies28.K28Q011.datum203.translatedRoot Elkies28.K28Q011.datum204.translatedRoot
    Elkies28.K28Q011.datum202.exponent Elkies28.K28Q011.datum203.exponent Elkies28.K28Q011.datum204.exponent
    Elkies28.K28Q011.datum202.root Elkies28.K28Q011.datum203.root Elkies28.K28Q011.datum204.root
    22019 22020 22021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum202 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum202 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum203 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum203 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum204 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum204 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum204 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137336) =
      [(22019, 2), (22020, 2), (22021, 2)])

/-- Fully split scalar CSR row 137337, above 249499. -/
theorem row_137337 : ordinaryPi (FullData.A.row (137337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249499) := ⟨Elkies28.K28Q011.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137337 : Fin 149155) 249499
    Elkies28.K28Q011.datum207.translatedRoot Elkies28.K28Q011.datum208.translatedRoot Elkies28.K28Q011.datum209.translatedRoot
    Elkies28.K28Q011.datum207.exponent Elkies28.K28Q011.datum208.exponent Elkies28.K28Q011.datum209.exponent
    Elkies28.K28Q011.datum207.root Elkies28.K28Q011.datum208.root Elkies28.K28Q011.datum209.root
    22024 22025 22026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum207 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum207 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum207 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum208 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum208 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum208 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum209 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum209 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum209 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137337) =
      [(22024, 2), (22025, 2), (22026, 2)])

/-- Fully split scalar CSR row 137338, above 249517. -/
theorem row_137338 : ordinaryPi (FullData.A.row (137338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249517) := ⟨Elkies28.K28Q011.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137338 : Fin 149155) 249517
    Elkies28.K28Q011.datum211.translatedRoot Elkies28.K28Q011.datum212.translatedRoot Elkies28.K28Q011.datum213.translatedRoot
    Elkies28.K28Q011.datum211.exponent Elkies28.K28Q011.datum212.exponent Elkies28.K28Q011.datum213.exponent
    Elkies28.K28Q011.datum211.root Elkies28.K28Q011.datum212.root Elkies28.K28Q011.datum213.root
    22028 22029 22030
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum211 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum211 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum211 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum212 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum212 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum212 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum213 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum213 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum213 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22030, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137338) =
      [(22028, 2), (22029, 2), (22030, 2)])

/-- Fully split scalar CSR row 137339, above 249521. -/
theorem row_137339 : ordinaryPi (FullData.A.row (137339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249521) := ⟨Elkies28.K28Q011.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137339 : Fin 149155) 249521
    Elkies28.K28Q011.datum214.translatedRoot Elkies28.K28Q011.datum215.translatedRoot Elkies28.K28Q011.datum216.translatedRoot
    Elkies28.K28Q011.datum214.exponent Elkies28.K28Q011.datum215.exponent Elkies28.K28Q011.datum216.exponent
    Elkies28.K28Q011.datum214.root Elkies28.K28Q011.datum215.root Elkies28.K28Q011.datum216.root
    22031 22032 22033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum214 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum214 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum214 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum215 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum215 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum216 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum216 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum216 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137339) =
      [(22031, 2), (22032, 2), (22033, 2)])

/-- Fully split scalar CSR row 137340, above 249607. -/
theorem row_137340 : ordinaryPi (FullData.A.row (137340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249607) := ⟨Elkies28.K28Q011.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137340 : Fin 149155) 249607
    Elkies28.K28Q011.datum222.translatedRoot Elkies28.K28Q011.datum223.translatedRoot Elkies28.K28Q011.datum224.translatedRoot
    Elkies28.K28Q011.datum222.exponent Elkies28.K28Q011.datum223.exponent Elkies28.K28Q011.datum224.exponent
    Elkies28.K28Q011.datum222.root Elkies28.K28Q011.datum223.root Elkies28.K28Q011.datum224.root
    22039 22040 22041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum222 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum222 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum222 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum223 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum223 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum223 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum224 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum224 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137340) =
      [(22039, 2), (22040, 2), (22041, 2)])

/-- Fully split scalar CSR row 137341, above 249647. -/
theorem row_137341 : ordinaryPi (FullData.A.row (137341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249647) := ⟨Elkies28.K28Q011.datum225.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137341 : Fin 149155) 249647
    Elkies28.K28Q011.datum225.translatedRoot Elkies28.K28Q011.datum226.translatedRoot Elkies28.K28Q011.datum227.translatedRoot
    Elkies28.K28Q011.datum225.exponent Elkies28.K28Q011.datum226.exponent Elkies28.K28Q011.datum227.exponent
    Elkies28.K28Q011.datum225.root Elkies28.K28Q011.datum226.root Elkies28.K28Q011.datum227.root
    22042 22043 22044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum225 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum225 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum225 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum226 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum226 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum226 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum227 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum227 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum227 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137341) =
      [(22042, 2), (22043, 2), (22044, 2)])

/-- Fully split scalar CSR row 137342, above 249677. -/
theorem row_137342 : ordinaryPi (FullData.A.row (137342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249677) := ⟨Elkies28.K28Q011.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137342 : Fin 149155) 249677
    Elkies28.K28Q011.datum228.translatedRoot Elkies28.K28Q011.datum229.translatedRoot Elkies28.K28Q011.datum230.translatedRoot
    Elkies28.K28Q011.datum228.exponent Elkies28.K28Q011.datum229.exponent Elkies28.K28Q011.datum230.exponent
    Elkies28.K28Q011.datum228.root Elkies28.K28Q011.datum229.root Elkies28.K28Q011.datum230.root
    22045 22046 22047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum228 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum228 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum228 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum229 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum229 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum229 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum230 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum230 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum230 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137342) =
      [(22045, 2), (22046, 2), (22047, 2)])

/-- Fully split scalar CSR row 137343, above 249727. -/
theorem row_137343 : ordinaryPi (FullData.A.row (137343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249727) := ⟨Elkies28.K28Q011.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137343 : Fin 149155) 249727
    Elkies28.K28Q011.datum233.translatedRoot Elkies28.K28Q011.datum234.translatedRoot Elkies28.K28Q011.datum235.translatedRoot
    Elkies28.K28Q011.datum233.exponent Elkies28.K28Q011.datum234.exponent Elkies28.K28Q011.datum235.exponent
    Elkies28.K28Q011.datum233.root Elkies28.K28Q011.datum234.root Elkies28.K28Q011.datum235.root
    22050 22051 22052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum233 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum233 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum233 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum234 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum234 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum234 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum235 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum235 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum235 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137343) =
      [(22050, 2), (22051, 2), (22052, 2)])

/-- Fully split scalar CSR row 137344, above 249797. -/
theorem row_137344 : ordinaryPi (FullData.A.row (137344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249797) := ⟨Elkies28.K28Q011.datum238.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137344 : Fin 149155) 249797
    Elkies28.K28Q011.datum238.translatedRoot Elkies28.K28Q011.datum239.translatedRoot Elkies28.K28Q011.datum240.translatedRoot
    Elkies28.K28Q011.datum238.exponent Elkies28.K28Q011.datum239.exponent Elkies28.K28Q011.datum240.exponent
    Elkies28.K28Q011.datum238.root Elkies28.K28Q011.datum239.root Elkies28.K28Q011.datum240.root
    22055 22056 22057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum238 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum238 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum238 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum239 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum239 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum239 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum240 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum240 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum240 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137344) =
      [(22055, 2), (22056, 2), (22057, 2)])

/-- Fully split scalar CSR row 137345, above 249811. -/
theorem row_137345 : ordinaryPi (FullData.A.row (137345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249811) := ⟨Elkies28.K28Q011.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137345 : Fin 149155) 249811
    Elkies28.K28Q011.datum241.translatedRoot Elkies28.K28Q011.datum242.translatedRoot Elkies28.K28Q011.datum243.translatedRoot
    Elkies28.K28Q011.datum241.exponent Elkies28.K28Q011.datum242.exponent Elkies28.K28Q011.datum243.exponent
    Elkies28.K28Q011.datum241.root Elkies28.K28Q011.datum242.root Elkies28.K28Q011.datum243.root
    22058 22059 22060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum241 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum241 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum241 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum242 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum242 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum242 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum243 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum243 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum243 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137345) =
      [(22058, 2), (22059, 2), (22060, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
