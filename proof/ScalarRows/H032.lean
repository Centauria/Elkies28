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
/-- Fully split scalar CSR row 136846, above 214283. -/
theorem row_136846 : ordinaryPi (FullData.A.row (136846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214283) := ⟨Elkies28.K28Q004.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136846 : Fin 149155) 214283
    Elkies28.K28Q004.datum131.translatedRoot Elkies28.K28Q004.datum132.translatedRoot Elkies28.K28Q004.datum133.translatedRoot
    Elkies28.K28Q004.datum131.exponent Elkies28.K28Q004.datum132.exponent Elkies28.K28Q004.datum133.exponent
    Elkies28.K28Q004.datum131.root Elkies28.K28Q004.datum132.root Elkies28.K28Q004.datum133.root
    19148 19149 19150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum131 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum131 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum132 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum132 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum133 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum133 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136846) =
      [(19148, 2), (19149, 2), (19150, 2)])

/-- Fully split scalar CSR row 136847, above 214309. -/
theorem row_136847 : ordinaryPi (FullData.A.row (136847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214309) := ⟨Elkies28.K28Q004.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136847 : Fin 149155) 214309
    Elkies28.K28Q004.datum135.translatedRoot Elkies28.K28Q004.datum136.translatedRoot Elkies28.K28Q004.datum137.translatedRoot
    Elkies28.K28Q004.datum135.exponent Elkies28.K28Q004.datum136.exponent Elkies28.K28Q004.datum137.exponent
    Elkies28.K28Q004.datum135.root Elkies28.K28Q004.datum136.root Elkies28.K28Q004.datum137.root
    19152 19153 19154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum135 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum135 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum136 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum136 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum137 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum137 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136847) =
      [(19152, 2), (19153, 2), (19154, 2)])

/-- Fully split scalar CSR row 136848, above 214351. -/
theorem row_136848 : ordinaryPi (FullData.A.row (136848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214351) := ⟨Elkies28.K28Q004.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136848 : Fin 149155) 214351
    Elkies28.K28Q004.datum138.translatedRoot Elkies28.K28Q004.datum139.translatedRoot Elkies28.K28Q004.datum140.translatedRoot
    Elkies28.K28Q004.datum138.exponent Elkies28.K28Q004.datum139.exponent Elkies28.K28Q004.datum140.exponent
    Elkies28.K28Q004.datum138.root Elkies28.K28Q004.datum139.root Elkies28.K28Q004.datum140.root
    19155 19156 19157
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum138 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum138 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum139 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum139 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum140 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum140 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19157, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136848) =
      [(19155, 2), (19156, 2), (19157, 2)])

/-- Fully split scalar CSR row 136849, above 214433. -/
theorem row_136849 : ordinaryPi (FullData.A.row (136849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214433) := ⟨Elkies28.K28Q004.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136849 : Fin 149155) 214433
    Elkies28.K28Q004.datum143.translatedRoot Elkies28.K28Q004.datum144.translatedRoot Elkies28.K28Q004.datum145.translatedRoot
    Elkies28.K28Q004.datum143.exponent Elkies28.K28Q004.datum144.exponent Elkies28.K28Q004.datum145.exponent
    Elkies28.K28Q004.datum143.root Elkies28.K28Q004.datum144.root Elkies28.K28Q004.datum145.root
    19160 19161 19162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum143 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum143 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum144 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum144 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum145 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum145 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136849) =
      [(19160, 2), (19161, 2), (19162, 2)])

/-- Fully split scalar CSR row 136850, above 214451. -/
theorem row_136850 : ordinaryPi (FullData.A.row (136850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214451) := ⟨Elkies28.K28Q004.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136850 : Fin 149155) 214451
    Elkies28.K28Q004.datum147.translatedRoot Elkies28.K28Q004.datum148.translatedRoot Elkies28.K28Q004.datum149.translatedRoot
    Elkies28.K28Q004.datum147.exponent Elkies28.K28Q004.datum148.exponent Elkies28.K28Q004.datum149.exponent
    Elkies28.K28Q004.datum147.root Elkies28.K28Q004.datum148.root Elkies28.K28Q004.datum149.root
    19164 19165 19166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum147 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum147 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum148 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum148 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum149 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum149 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136850) =
      [(19164, 2), (19165, 2), (19166, 2)])

/-- Fully split scalar CSR row 136851, above 214507. -/
theorem row_136851 : ordinaryPi (FullData.A.row (136851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214507) := ⟨Elkies28.K28Q004.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136851 : Fin 149155) 214507
    Elkies28.K28Q004.datum154.translatedRoot Elkies28.K28Q004.datum155.translatedRoot Elkies28.K28Q004.datum156.translatedRoot
    Elkies28.K28Q004.datum154.exponent Elkies28.K28Q004.datum155.exponent Elkies28.K28Q004.datum156.exponent
    Elkies28.K28Q004.datum154.root Elkies28.K28Q004.datum155.root Elkies28.K28Q004.datum156.root
    19171 19172 19173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum154 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum154 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum155 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum155 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum156 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum156 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136851) =
      [(19171, 2), (19172, 2), (19173, 2)])

/-- Fully split scalar CSR row 136852, above 214589. -/
theorem row_136852 : ordinaryPi (FullData.A.row (136852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214589) := ⟨Elkies28.K28Q004.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136852 : Fin 149155) 214589
    Elkies28.K28Q004.datum161.translatedRoot Elkies28.K28Q004.datum162.translatedRoot Elkies28.K28Q004.datum163.translatedRoot
    Elkies28.K28Q004.datum161.exponent Elkies28.K28Q004.datum162.exponent Elkies28.K28Q004.datum163.exponent
    Elkies28.K28Q004.datum161.root Elkies28.K28Q004.datum162.root Elkies28.K28Q004.datum163.root
    19178 19179 19180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum161 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum161 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum162 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum162 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum163 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum163 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136852) =
      [(19178, 2), (19179, 2), (19180, 2)])

/-- Fully split scalar CSR row 136853, above 214667. -/
theorem row_136853 : ordinaryPi (FullData.A.row (136853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214667) := ⟨Elkies28.K28Q004.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136853 : Fin 149155) 214667
    Elkies28.K28Q004.datum166.translatedRoot Elkies28.K28Q004.datum167.translatedRoot Elkies28.K28Q004.datum168.translatedRoot
    Elkies28.K28Q004.datum166.exponent Elkies28.K28Q004.datum167.exponent Elkies28.K28Q004.datum168.exponent
    Elkies28.K28Q004.datum166.root Elkies28.K28Q004.datum167.root Elkies28.K28Q004.datum168.root
    19183 19184 19185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum166 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum166 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum167 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum167 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum168 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum168 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136853) =
      [(19183, 2), (19184, 2), (19185, 2)])

/-- Fully split scalar CSR row 136854, above 214729. -/
theorem row_136854 : ordinaryPi (FullData.A.row (136854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214729) := ⟨Elkies28.K28Q004.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136854 : Fin 149155) 214729
    Elkies28.K28Q004.datum170.translatedRoot Elkies28.K28Q004.datum171.translatedRoot Elkies28.K28Q004.datum172.translatedRoot
    Elkies28.K28Q004.datum170.exponent Elkies28.K28Q004.datum171.exponent Elkies28.K28Q004.datum172.exponent
    Elkies28.K28Q004.datum170.root Elkies28.K28Q004.datum171.root Elkies28.K28Q004.datum172.root
    19187 19188 19189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum170 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum170 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum171 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum171 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum172 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum172 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136854) =
      [(19187, 2), (19188, 2), (19189, 2)])

/-- Fully split scalar CSR row 136855, above 214849. -/
theorem row_136855 : ordinaryPi (FullData.A.row (136855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214849) := ⟨Elkies28.K28Q004.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136855 : Fin 149155) 214849
    Elkies28.K28Q004.datum182.translatedRoot Elkies28.K28Q004.datum183.translatedRoot Elkies28.K28Q004.datum184.translatedRoot
    Elkies28.K28Q004.datum182.exponent Elkies28.K28Q004.datum183.exponent Elkies28.K28Q004.datum184.exponent
    Elkies28.K28Q004.datum182.root Elkies28.K28Q004.datum183.root Elkies28.K28Q004.datum184.root
    19199 19200 19201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum182 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum182 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum183 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum183 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum184 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum184 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136855) =
      [(19199, 2), (19200, 2), (19201, 2)])

/-- Fully split scalar CSR row 136856, above 215077. -/
theorem row_136856 : ordinaryPi (FullData.A.row (136856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215077) := ⟨Elkies28.K28Q004.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136856 : Fin 149155) 215077
    Elkies28.K28Q004.datum190.translatedRoot Elkies28.K28Q004.datum191.translatedRoot Elkies28.K28Q004.datum192.translatedRoot
    Elkies28.K28Q004.datum190.exponent Elkies28.K28Q004.datum191.exponent Elkies28.K28Q004.datum192.exponent
    Elkies28.K28Q004.datum190.root Elkies28.K28Q004.datum191.root Elkies28.K28Q004.datum192.root
    19207 19208 19209
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum190 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum190 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum191 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum191 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum192 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum192 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19209, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136856) =
      [(19207, 2), (19208, 2), (19209, 2)])

/-- Fully split scalar CSR row 136857, above 215141. -/
theorem row_136857 : ordinaryPi (FullData.A.row (136857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215141) := ⟨Elkies28.K28Q004.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136857 : Fin 149155) 215141
    Elkies28.K28Q004.datum195.translatedRoot Elkies28.K28Q004.datum196.translatedRoot Elkies28.K28Q004.datum197.translatedRoot
    Elkies28.K28Q004.datum195.exponent Elkies28.K28Q004.datum196.exponent Elkies28.K28Q004.datum197.exponent
    Elkies28.K28Q004.datum195.root Elkies28.K28Q004.datum196.root Elkies28.K28Q004.datum197.root
    19212 19213 19214
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum195 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum195 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum196 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum196 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum196 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum197 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum197 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19214, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136857) =
      [(19212, 2), (19213, 2), (19214, 2)])

/-- Fully split scalar CSR row 136858, above 215279. -/
theorem row_136858 : ordinaryPi (FullData.A.row (136858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215279) := ⟨Elkies28.K28Q004.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136858 : Fin 149155) 215279
    Elkies28.K28Q004.datum203.translatedRoot Elkies28.K28Q004.datum204.translatedRoot Elkies28.K28Q004.datum205.translatedRoot
    Elkies28.K28Q004.datum203.exponent Elkies28.K28Q004.datum204.exponent Elkies28.K28Q004.datum205.exponent
    Elkies28.K28Q004.datum203.root Elkies28.K28Q004.datum204.root Elkies28.K28Q004.datum205.root
    19220 19221 19222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum203 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum203 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum204 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum204 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum204 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum205 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum205 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum205 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136858) =
      [(19220, 2), (19221, 2), (19222, 2)])

/-- Fully split scalar CSR row 136859, above 215297. -/
theorem row_136859 : ordinaryPi (FullData.A.row (136859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215297) := ⟨Elkies28.K28Q004.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136859 : Fin 149155) 215297
    Elkies28.K28Q004.datum206.translatedRoot Elkies28.K28Q004.datum207.translatedRoot Elkies28.K28Q004.datum208.translatedRoot
    Elkies28.K28Q004.datum206.exponent Elkies28.K28Q004.datum207.exponent Elkies28.K28Q004.datum208.exponent
    Elkies28.K28Q004.datum206.root Elkies28.K28Q004.datum207.root Elkies28.K28Q004.datum208.root
    19223 19224 19225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum206 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum206 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum206 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum207 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum207 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum207 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum208 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum208 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum208 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136859) =
      [(19223, 2), (19224, 2), (19225, 2)])

/-- Fully split scalar CSR row 136860, above 215317. -/
theorem row_136860 : ordinaryPi (FullData.A.row (136860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215317) := ⟨Elkies28.K28Q004.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136860 : Fin 149155) 215317
    Elkies28.K28Q004.datum210.translatedRoot Elkies28.K28Q004.datum211.translatedRoot Elkies28.K28Q004.datum212.translatedRoot
    Elkies28.K28Q004.datum210.exponent Elkies28.K28Q004.datum211.exponent Elkies28.K28Q004.datum212.exponent
    Elkies28.K28Q004.datum210.root Elkies28.K28Q004.datum211.root Elkies28.K28Q004.datum212.root
    19227 19228 19229
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum210 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum210 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum210 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum211 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum211 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum211 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum212 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum212 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum212 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19229, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136860) =
      [(19227, 2), (19228, 2), (19229, 2)])

/-- Fully split scalar CSR row 136861, above 215351. -/
theorem row_136861 : ordinaryPi (FullData.A.row (136861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215351) := ⟨Elkies28.K28Q004.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136861 : Fin 149155) 215351
    Elkies28.K28Q004.datum214.translatedRoot Elkies28.K28Q004.datum215.translatedRoot Elkies28.K28Q004.datum216.translatedRoot
    Elkies28.K28Q004.datum214.exponent Elkies28.K28Q004.datum215.exponent Elkies28.K28Q004.datum216.exponent
    Elkies28.K28Q004.datum214.root Elkies28.K28Q004.datum215.root Elkies28.K28Q004.datum216.root
    19231 19232 19233
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum214 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum214 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum214 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum215 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum215 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum216 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum216 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum216 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19233, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136861) =
      [(19231, 2), (19232, 2), (19233, 2)])

/-- Fully split scalar CSR row 136862, above 215417. -/
theorem row_136862 : ordinaryPi (FullData.A.row (136862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215417) := ⟨Elkies28.K28Q004.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136862 : Fin 149155) 215417
    Elkies28.K28Q004.datum220.translatedRoot Elkies28.K28Q004.datum221.translatedRoot Elkies28.K28Q004.datum222.translatedRoot
    Elkies28.K28Q004.datum220.exponent Elkies28.K28Q004.datum221.exponent Elkies28.K28Q004.datum222.exponent
    Elkies28.K28Q004.datum220.root Elkies28.K28Q004.datum221.root Elkies28.K28Q004.datum222.root
    19237 19238 19239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum220 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum220 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum220 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum221 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum221 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum221 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum222 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum222 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum222 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136862) =
      [(19237, 2), (19238, 2), (19239, 2)])

/-- Fully split scalar CSR row 136863, above 215483. -/
theorem row_136863 : ordinaryPi (FullData.A.row (136863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215483) := ⟨Elkies28.K28Q004.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136863 : Fin 149155) 215483
    Elkies28.K28Q004.datum227.translatedRoot Elkies28.K28Q004.datum228.translatedRoot Elkies28.K28Q004.datum229.translatedRoot
    Elkies28.K28Q004.datum227.exponent Elkies28.K28Q004.datum228.exponent Elkies28.K28Q004.datum229.exponent
    Elkies28.K28Q004.datum227.root Elkies28.K28Q004.datum228.root Elkies28.K28Q004.datum229.root
    19244 19245 19246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum227 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum227 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum227 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum228 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum228 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum228 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum229 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum229 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum229 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136863) =
      [(19244, 2), (19245, 2), (19246, 2)])

/-- Fully split scalar CSR row 136864, above 215507. -/
theorem row_136864 : ordinaryPi (FullData.A.row (136864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215507) := ⟨Elkies28.K28Q004.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136864 : Fin 149155) 215507
    Elkies28.K28Q004.datum231.translatedRoot Elkies28.K28Q004.datum232.translatedRoot Elkies28.K28Q004.datum233.translatedRoot
    Elkies28.K28Q004.datum231.exponent Elkies28.K28Q004.datum232.exponent Elkies28.K28Q004.datum233.exponent
    Elkies28.K28Q004.datum231.root Elkies28.K28Q004.datum232.root Elkies28.K28Q004.datum233.root
    19248 19249 19250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum231 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum231 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum231 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum232 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum232 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum232 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum233 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum233 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum233 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136864) =
      [(19248, 2), (19249, 2), (19250, 2)])

/-- Fully split scalar CSR row 136865, above 215521. -/
theorem row_136865 : ordinaryPi (FullData.A.row (136865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215521) := ⟨Elkies28.K28Q004.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136865 : Fin 149155) 215521
    Elkies28.K28Q004.datum234.translatedRoot Elkies28.K28Q004.datum235.translatedRoot Elkies28.K28Q004.datum236.translatedRoot
    Elkies28.K28Q004.datum234.exponent Elkies28.K28Q004.datum235.exponent Elkies28.K28Q004.datum236.exponent
    Elkies28.K28Q004.datum234.root Elkies28.K28Q004.datum235.root Elkies28.K28Q004.datum236.root
    19251 19252 19253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum234 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum234 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum234 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum235 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum235 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum235 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum236 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum236 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136865) =
      [(19251, 2), (19252, 2), (19253, 2)])

/-- Fully split scalar CSR row 136866, above 215687. -/
theorem row_136866 : ordinaryPi (FullData.A.row (136866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215687) := ⟨Elkies28.K28Q004.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136866 : Fin 149155) 215687
    Elkies28.K28Q004.datum244.translatedRoot Elkies28.K28Q004.datum245.translatedRoot Elkies28.K28Q004.datum246.translatedRoot
    Elkies28.K28Q004.datum244.exponent Elkies28.K28Q004.datum245.exponent Elkies28.K28Q004.datum246.exponent
    Elkies28.K28Q004.datum244.root Elkies28.K28Q004.datum245.root Elkies28.K28Q004.datum246.root
    19261 19262 19263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum244 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum244 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum244 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum245 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum245 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum245 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum246 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum246 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum246 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136866) =
      [(19261, 2), (19262, 2), (19263, 2)])

/-- Fully split scalar CSR row 136867, above 215737. -/
theorem row_136867 : ordinaryPi (FullData.A.row (136867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215737) := ⟨Elkies28.K28Q004.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136867 : Fin 149155) 215737
    Elkies28.K28Q004.datum249.translatedRoot Elkies28.K28Q004.datum250.translatedRoot Elkies28.K28Q004.datum251.translatedRoot
    Elkies28.K28Q004.datum249.exponent Elkies28.K28Q004.datum250.exponent Elkies28.K28Q004.datum251.exponent
    Elkies28.K28Q004.datum249.root Elkies28.K28Q004.datum250.root Elkies28.K28Q004.datum251.root
    19266 19267 19268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum249 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum249 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum249 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum250 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum250 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum250 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum251 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum251 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136867) =
      [(19266, 2), (19267, 2), (19268, 2)])

/-- Fully split scalar CSR row 136868, above 215797. -/
theorem row_136868 : ordinaryPi (FullData.A.row (136868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215797) := ⟨Elkies28.K28Q004.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136868 : Fin 149155) 215797
    Elkies28.K28Q004.datum253.translatedRoot Elkies28.K28Q004.datum254.translatedRoot Elkies28.K28Q004.datum255.translatedRoot
    Elkies28.K28Q004.datum253.exponent Elkies28.K28Q004.datum254.exponent Elkies28.K28Q004.datum255.exponent
    Elkies28.K28Q004.datum253.root Elkies28.K28Q004.datum254.root Elkies28.K28Q004.datum255.root
    19270 19271 19272
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum253 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum253 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum254 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum254 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum254 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum255 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum255 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum255 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19272, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136868) =
      [(19270, 2), (19271, 2), (19272, 2)])

/-- Fully split scalar CSR row 136869, above 215857. -/
theorem row_136869 : ordinaryPi (FullData.A.row (136869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215857) := ⟨Elkies28.K28Q004.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136869 : Fin 149155) 215857
    Elkies28.K28Q004.datum260.translatedRoot Elkies28.K28Q004.datum261.translatedRoot Elkies28.K28Q004.datum262.translatedRoot
    Elkies28.K28Q004.datum260.exponent Elkies28.K28Q004.datum261.exponent Elkies28.K28Q004.datum262.exponent
    Elkies28.K28Q004.datum260.root Elkies28.K28Q004.datum261.root Elkies28.K28Q004.datum262.root
    19277 19278 19279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum260 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum260 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum260 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum261 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum261 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum262 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum262 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum262 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136869) =
      [(19277, 2), (19278, 2), (19279, 2)])

/-- Fully split scalar CSR row 136870, above 215863. -/
theorem row_136870 : ordinaryPi (FullData.A.row (136870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215863) := ⟨Elkies28.K28Q004.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136870 : Fin 149155) 215863
    Elkies28.K28Q004.datum263.translatedRoot Elkies28.K28Q004.datum264.translatedRoot Elkies28.K28Q004.datum265.translatedRoot
    Elkies28.K28Q004.datum263.exponent Elkies28.K28Q004.datum264.exponent Elkies28.K28Q004.datum265.exponent
    Elkies28.K28Q004.datum263.root Elkies28.K28Q004.datum264.root Elkies28.K28Q004.datum265.root
    19280 19281 19282
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum263 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum263 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum264 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum264 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum265 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum265 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19282, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136870) =
      [(19280, 2), (19281, 2), (19282, 2)])

/-- Fully split scalar CSR row 136871, above 215899. -/
theorem row_136871 : ordinaryPi (FullData.A.row (136871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215899) := ⟨Elkies28.K28Q004.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136871 : Fin 149155) 215899
    Elkies28.K28Q004.datum266.translatedRoot Elkies28.K28Q004.datum267.translatedRoot Elkies28.K28Q004.datum268.translatedRoot
    Elkies28.K28Q004.datum266.exponent Elkies28.K28Q004.datum267.exponent Elkies28.K28Q004.datum268.exponent
    Elkies28.K28Q004.datum266.root Elkies28.K28Q004.datum267.root Elkies28.K28Q004.datum268.root
    19283 19284 19285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum266 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum266 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum267 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum267 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum267 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum268 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum268 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum268 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136871) =
      [(19283, 2), (19284, 2), (19285, 2)])

/-- Fully split scalar CSR row 136872, above 215939. -/
theorem row_136872 : ordinaryPi (FullData.A.row (136872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215939) := ⟨Elkies28.K28Q004.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136872 : Fin 149155) 215939
    Elkies28.K28Q004.datum270.translatedRoot Elkies28.K28Q004.datum271.translatedRoot Elkies28.K28Q004.datum272.translatedRoot
    Elkies28.K28Q004.datum270.exponent Elkies28.K28Q004.datum271.exponent Elkies28.K28Q004.datum272.exponent
    Elkies28.K28Q004.datum270.root Elkies28.K28Q004.datum271.root Elkies28.K28Q004.datum272.root
    19287 19288 19289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum270 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum270 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum270 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum271 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum271 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum271 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum272 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum272 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum272 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136872) =
      [(19287, 2), (19288, 2), (19289, 2)])

/-- Fully split scalar CSR row 136873, above 215981. -/
theorem row_136873 : ordinaryPi (FullData.A.row (136873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 215981) := ⟨Elkies28.K28Q004.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136873 : Fin 149155) 215981
    Elkies28.K28Q004.datum274.translatedRoot Elkies28.K28Q004.datum275.translatedRoot Elkies28.K28Q004.datum276.translatedRoot
    Elkies28.K28Q004.datum274.exponent Elkies28.K28Q004.datum275.exponent Elkies28.K28Q004.datum276.exponent
    Elkies28.K28Q004.datum274.root Elkies28.K28Q004.datum275.root Elkies28.K28Q004.datum276.root
    19291 19292 19293
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum274 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum274 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum274 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum275 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum275 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum275 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum276 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum276 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19293, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136873) =
      [(19291, 2), (19292, 2), (19293, 2)])

/-- Fully split scalar CSR row 136874, above 216173. -/
theorem row_136874 : ordinaryPi (FullData.A.row (136874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 216173) := ⟨Elkies28.K28Q004.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136874 : Fin 149155) 216173
    Elkies28.K28Q004.datum286.translatedRoot Elkies28.K28Q004.datum287.translatedRoot Elkies28.K28Q004.datum288.translatedRoot
    Elkies28.K28Q004.datum286.exponent Elkies28.K28Q004.datum287.exponent Elkies28.K28Q004.datum288.exponent
    Elkies28.K28Q004.datum286.root Elkies28.K28Q004.datum287.root Elkies28.K28Q004.datum288.root
    19303 19304 19305
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum286 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum286 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum286 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum287 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum287 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum287 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum288 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum288 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum288 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19305, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136874) =
      [(19303, 2), (19304, 2), (19305, 2)])

/-- Fully split scalar CSR row 136875, above 216179. -/
theorem row_136875 : ordinaryPi (FullData.A.row (136875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 216179) := ⟨Elkies28.K28Q004.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136875 : Fin 149155) 216179
    Elkies28.K28Q004.datum289.translatedRoot Elkies28.K28Q004.datum290.translatedRoot Elkies28.K28Q004.datum291.translatedRoot
    Elkies28.K28Q004.datum289.exponent Elkies28.K28Q004.datum290.exponent Elkies28.K28Q004.datum291.exponent
    Elkies28.K28Q004.datum289.root Elkies28.K28Q004.datum290.root Elkies28.K28Q004.datum291.root
    19306 19307 19308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum289 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum289 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum290 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum290 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum291 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum291 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136875) =
      [(19306, 2), (19307, 2), (19308, 2)])

/-- Fully split scalar CSR row 136876, above 216211. -/
theorem row_136876 : ordinaryPi (FullData.A.row (136876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 216211) := ⟨Elkies28.K28Q004.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136876 : Fin 149155) 216211
    Elkies28.K28Q004.datum292.translatedRoot Elkies28.K28Q004.datum293.translatedRoot Elkies28.K28Q004.datum294.translatedRoot
    Elkies28.K28Q004.datum292.exponent Elkies28.K28Q004.datum293.exponent Elkies28.K28Q004.datum294.exponent
    Elkies28.K28Q004.datum292.root Elkies28.K28Q004.datum293.root Elkies28.K28Q004.datum294.root
    19309 19310 19311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum292 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum292 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum292 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum293 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum293 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum293 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum294 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum294 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum294 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136876) =
      [(19309, 2), (19310, 2), (19311, 2)])

/-- Fully split scalar CSR row 136877, above 216263. -/
theorem row_136877 : ordinaryPi (FullData.A.row (136877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 216263) := ⟨Elkies28.K28Q004.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136877 : Fin 149155) 216263
    Elkies28.K28Q004.datum298.translatedRoot Elkies28.K28Q004.datum299.translatedRoot Elkies28.K28Q004.datum300.translatedRoot
    Elkies28.K28Q004.datum298.exponent Elkies28.K28Q004.datum299.exponent Elkies28.K28Q004.datum300.exponent
    Elkies28.K28Q004.datum298.root Elkies28.K28Q004.datum299.root Elkies28.K28Q004.datum300.root
    19315 19316 19317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum298 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum298 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum299 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum299 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum300 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum300 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136877) =
      [(19315, 2), (19316, 2), (19317, 2)])

/-- Fully split scalar CSR row 136878, above 216431. -/
theorem row_136878 : ordinaryPi (FullData.A.row (136878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 216431) := ⟨Elkies28.K28Q004.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136878 : Fin 149155) 216431
    Elkies28.K28Q004.datum307.translatedRoot Elkies28.K28Q004.datum308.translatedRoot Elkies28.K28Q004.datum309.translatedRoot
    Elkies28.K28Q004.datum307.exponent Elkies28.K28Q004.datum308.exponent Elkies28.K28Q004.datum309.exponent
    Elkies28.K28Q004.datum307.root Elkies28.K28Q004.datum308.root Elkies28.K28Q004.datum309.root
    19324 19325 19326
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum307 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum307 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum308 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum308 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum308 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum309 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum309 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum309 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19326, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136878) =
      [(19324, 2), (19325, 2), (19326, 2)])

/-- Fully split scalar CSR row 136879, above 216661. -/
theorem row_136879 : ordinaryPi (FullData.A.row (136879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 216661) := ⟨Elkies28.K28Q004.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136879 : Fin 149155) 216661
    Elkies28.K28Q004.datum321.translatedRoot Elkies28.K28Q004.datum322.translatedRoot Elkies28.K28Q004.datum323.translatedRoot
    Elkies28.K28Q004.datum321.exponent Elkies28.K28Q004.datum322.exponent Elkies28.K28Q004.datum323.exponent
    Elkies28.K28Q004.datum321.root Elkies28.K28Q004.datum322.root Elkies28.K28Q004.datum323.root
    19338 19339 19340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum321 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum321 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum321 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum322 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum322 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum322 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum323 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum323 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum323 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136879) =
      [(19338, 2), (19339, 2), (19340, 2)])

/-- Fully split scalar CSR row 136880, above 216731. -/
theorem row_136880 : ordinaryPi (FullData.A.row (136880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 216731) := ⟨Elkies28.K28Q004.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136880 : Fin 149155) 216731
    Elkies28.K28Q004.datum327.translatedRoot Elkies28.K28Q004.datum328.translatedRoot Elkies28.K28Q004.datum329.translatedRoot
    Elkies28.K28Q004.datum327.exponent Elkies28.K28Q004.datum328.exponent Elkies28.K28Q004.datum329.exponent
    Elkies28.K28Q004.datum327.root Elkies28.K28Q004.datum328.root Elkies28.K28Q004.datum329.root
    19344 19345 19346
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum327 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum327 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum327 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum328 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum328 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum328 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum329 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum329 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum329 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19346, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136880) =
      [(19344, 2), (19345, 2), (19346, 2)])

/-- Fully split scalar CSR row 136881, above 216751. -/
theorem row_136881 : ordinaryPi (FullData.A.row (136881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 216751) := ⟨Elkies28.K28Q004.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136881 : Fin 149155) 216751
    Elkies28.K28Q004.datum330.translatedRoot Elkies28.K28Q004.datum331.translatedRoot Elkies28.K28Q004.datum332.translatedRoot
    Elkies28.K28Q004.datum330.exponent Elkies28.K28Q004.datum331.exponent Elkies28.K28Q004.datum332.exponent
    Elkies28.K28Q004.datum330.root Elkies28.K28Q004.datum331.root Elkies28.K28Q004.datum332.root
    19347 19348 19349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum330 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum330 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum330 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum331 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum331 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum331 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum332 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum332 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum332 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136881) =
      [(19347, 2), (19348, 2), (19349, 2)])

/-- Fully split scalar CSR row 136882, above 217081. -/
theorem row_136882 : ordinaryPi (FullData.A.row (136882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217081) := ⟨Elkies28.K28Q004.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136882 : Fin 149155) 217081
    Elkies28.K28Q004.datum354.translatedRoot Elkies28.K28Q004.datum355.translatedRoot Elkies28.K28Q004.datum356.translatedRoot
    Elkies28.K28Q004.datum354.exponent Elkies28.K28Q004.datum355.exponent Elkies28.K28Q004.datum356.exponent
    Elkies28.K28Q004.datum354.root Elkies28.K28Q004.datum355.root Elkies28.K28Q004.datum356.root
    19371 19372 19373
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum354 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum354 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum354 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum355 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum355 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum355 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum356 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum356 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum356 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19373, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136882) =
      [(19371, 2), (19372, 2), (19373, 2)])

/-- Fully split scalar CSR row 136883, above 217207. -/
theorem row_136883 : ordinaryPi (FullData.A.row (136883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217207) := ⟨Elkies28.K28Q004.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136883 : Fin 149155) 217207
    Elkies28.K28Q004.datum360.translatedRoot Elkies28.K28Q004.datum361.translatedRoot Elkies28.K28Q004.datum362.translatedRoot
    Elkies28.K28Q004.datum360.exponent Elkies28.K28Q004.datum361.exponent Elkies28.K28Q004.datum362.exponent
    Elkies28.K28Q004.datum360.root Elkies28.K28Q004.datum361.root Elkies28.K28Q004.datum362.root
    19377 19378 19379
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum360 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum360 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum360 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum361 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum361 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum361 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum362 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum362 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum362 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19379, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136883) =
      [(19377, 2), (19378, 2), (19379, 2)])

/-- Fully split scalar CSR row 136884, above 217241. -/
theorem row_136884 : ordinaryPi (FullData.A.row (136884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217241) := ⟨Elkies28.K28Q004.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136884 : Fin 149155) 217241
    Elkies28.K28Q004.datum366.translatedRoot Elkies28.K28Q004.datum367.translatedRoot Elkies28.K28Q004.datum368.translatedRoot
    Elkies28.K28Q004.datum366.exponent Elkies28.K28Q004.datum367.exponent Elkies28.K28Q004.datum368.exponent
    Elkies28.K28Q004.datum366.root Elkies28.K28Q004.datum367.root Elkies28.K28Q004.datum368.root
    19383 19384 19385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum366 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum366 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum366 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum367 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum367 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum367 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum368 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum368 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum368 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136884) =
      [(19383, 2), (19384, 2), (19385, 2)])

/-- Fully split scalar CSR row 136885, above 217339. -/
theorem row_136885 : ordinaryPi (FullData.A.row (136885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217339) := ⟨Elkies28.K28Q004.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136885 : Fin 149155) 217339
    Elkies28.K28Q004.datum374.translatedRoot Elkies28.K28Q004.datum375.translatedRoot Elkies28.K28Q004.datum376.translatedRoot
    Elkies28.K28Q004.datum374.exponent Elkies28.K28Q004.datum375.exponent Elkies28.K28Q004.datum376.exponent
    Elkies28.K28Q004.datum374.root Elkies28.K28Q004.datum375.root Elkies28.K28Q004.datum376.root
    19391 19392 19393
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum374 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum374 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum374 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum375 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum375 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum375 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum376 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum376 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum376 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19393, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136885) =
      [(19391, 2), (19392, 2), (19393, 2)])

/-- Fully split scalar CSR row 136886, above 217369. -/
theorem row_136886 : ordinaryPi (FullData.A.row (136886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217369) := ⟨Elkies28.K28Q004.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136886 : Fin 149155) 217369
    Elkies28.K28Q004.datum380.translatedRoot Elkies28.K28Q004.datum381.translatedRoot Elkies28.K28Q004.datum382.translatedRoot
    Elkies28.K28Q004.datum380.exponent Elkies28.K28Q004.datum381.exponent Elkies28.K28Q004.datum382.exponent
    Elkies28.K28Q004.datum380.root Elkies28.K28Q004.datum381.root Elkies28.K28Q004.datum382.root
    19397 19398 19399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum380 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum380 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum380 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum381 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum381 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum381 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum382 ∈ Elkies28.K28C096.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum382 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum382 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136886) =
      [(19397, 2), (19398, 2), (19399, 2)])

/-- Fully split scalar CSR row 136887, above 217397. -/
theorem row_136887 : ordinaryPi (FullData.A.row (136887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217397) := ⟨Elkies28.K28Q004.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136887 : Fin 149155) 217397
    Elkies28.K28Q004.datum383.translatedRoot Elkies28.K28Q004.datum384.translatedRoot Elkies28.K28Q004.datum385.translatedRoot
    Elkies28.K28Q004.datum383.exponent Elkies28.K28Q004.datum384.exponent Elkies28.K28Q004.datum385.exponent
    Elkies28.K28Q004.datum383.root Elkies28.K28Q004.datum384.root Elkies28.K28Q004.datum385.root
    19400 19401 19402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum383 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum383 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum383 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum384 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum384 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum384 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum385 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum385 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum385 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136887) =
      [(19400, 2), (19401, 2), (19402, 2)])

/-- Fully split scalar CSR row 136888, above 217439. -/
theorem row_136888 : ordinaryPi (FullData.A.row (136888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217439) := ⟨Elkies28.K28Q004.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136888 : Fin 149155) 217439
    Elkies28.K28Q004.datum390.translatedRoot Elkies28.K28Q004.datum391.translatedRoot Elkies28.K28Q004.datum392.translatedRoot
    Elkies28.K28Q004.datum390.exponent Elkies28.K28Q004.datum391.exponent Elkies28.K28Q004.datum392.exponent
    Elkies28.K28Q004.datum390.root Elkies28.K28Q004.datum391.root Elkies28.K28Q004.datum392.root
    19407 19408 19409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum390 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum390 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum390 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum391 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum391 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum391 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum392 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum392 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum392 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136888) =
      [(19407, 2), (19408, 2), (19409, 2)])

/-- Fully split scalar CSR row 136889, above 217457. -/
theorem row_136889 : ordinaryPi (FullData.A.row (136889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217457) := ⟨Elkies28.K28Q004.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136889 : Fin 149155) 217457
    Elkies28.K28Q004.datum393.translatedRoot Elkies28.K28Q004.datum394.translatedRoot Elkies28.K28Q004.datum395.translatedRoot
    Elkies28.K28Q004.datum393.exponent Elkies28.K28Q004.datum394.exponent Elkies28.K28Q004.datum395.exponent
    Elkies28.K28Q004.datum393.root Elkies28.K28Q004.datum394.root Elkies28.K28Q004.datum395.root
    19410 19411 19412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum393 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum393 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum393 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum394 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum394 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum394 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum395 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum395 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum395 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136889) =
      [(19410, 2), (19411, 2), (19412, 2)])

/-- Fully split scalar CSR row 136890, above 217463. -/
theorem row_136890 : ordinaryPi (FullData.A.row (136890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217463) := ⟨Elkies28.K28Q004.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136890 : Fin 149155) 217463
    Elkies28.K28Q004.datum396.translatedRoot Elkies28.K28Q004.datum397.translatedRoot Elkies28.K28Q004.datum398.translatedRoot
    Elkies28.K28Q004.datum396.exponent Elkies28.K28Q004.datum397.exponent Elkies28.K28Q004.datum398.exponent
    Elkies28.K28Q004.datum396.root Elkies28.K28Q004.datum397.root Elkies28.K28Q004.datum398.root
    19413 19414 19415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum396 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum396 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum396 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum397 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum397 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum397 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum398 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum398 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum398 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136890) =
      [(19413, 2), (19414, 2), (19415, 2)])

/-- Fully split scalar CSR row 136891, above 217579. -/
theorem row_136891 : ordinaryPi (FullData.A.row (136891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217579) := ⟨Elkies28.K28Q005.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136891 : Fin 149155) 217579
    Elkies28.K28Q005.datum003.translatedRoot Elkies28.K28Q005.datum004.translatedRoot Elkies28.K28Q005.datum005.translatedRoot
    Elkies28.K28Q005.datum003.exponent Elkies28.K28Q005.datum004.exponent Elkies28.K28Q005.datum005.exponent
    Elkies28.K28Q005.datum003.root Elkies28.K28Q005.datum004.root Elkies28.K28Q005.datum005.root
    19420 19421 19422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum003 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum003 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum004 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum004 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum005 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum005 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136891) =
      [(19420, 2), (19421, 2), (19422, 2)])

/-- Fully split scalar CSR row 136892, above 217717. -/
theorem row_136892 : ordinaryPi (FullData.A.row (136892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217717) := ⟨Elkies28.K28Q005.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136892 : Fin 149155) 217717
    Elkies28.K28Q005.datum008.translatedRoot Elkies28.K28Q005.datum009.translatedRoot Elkies28.K28Q005.datum010.translatedRoot
    Elkies28.K28Q005.datum008.exponent Elkies28.K28Q005.datum009.exponent Elkies28.K28Q005.datum010.exponent
    Elkies28.K28Q005.datum008.root Elkies28.K28Q005.datum009.root Elkies28.K28Q005.datum010.root
    19425 19426 19427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum008 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum008 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum009 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum009 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum010 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum010 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136892) =
      [(19425, 2), (19426, 2), (19427, 2)])

/-- Fully split scalar CSR row 136893, above 217727. -/
theorem row_136893 : ordinaryPi (FullData.A.row (136893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217727) := ⟨Elkies28.K28Q005.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136893 : Fin 149155) 217727
    Elkies28.K28Q005.datum011.translatedRoot Elkies28.K28Q005.datum012.translatedRoot Elkies28.K28Q005.datum013.translatedRoot
    Elkies28.K28Q005.datum011.exponent Elkies28.K28Q005.datum012.exponent Elkies28.K28Q005.datum013.exponent
    Elkies28.K28Q005.datum011.root Elkies28.K28Q005.datum012.root Elkies28.K28Q005.datum013.root
    19428 19429 19430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum011 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum011 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum012 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum012 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum013 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum013 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136893) =
      [(19428, 2), (19429, 2), (19430, 2)])

/-- Fully split scalar CSR row 136894, above 217781. -/
theorem row_136894 : ordinaryPi (FullData.A.row (136894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217781) := ⟨Elkies28.K28Q005.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136894 : Fin 149155) 217781
    Elkies28.K28Q005.datum017.translatedRoot Elkies28.K28Q005.datum018.translatedRoot Elkies28.K28Q005.datum019.translatedRoot
    Elkies28.K28Q005.datum017.exponent Elkies28.K28Q005.datum018.exponent Elkies28.K28Q005.datum019.exponent
    Elkies28.K28Q005.datum017.root Elkies28.K28Q005.datum018.root Elkies28.K28Q005.datum019.root
    19434 19435 19436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum017 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum017 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum018 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum018 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum019 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum019 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136894) =
      [(19434, 2), (19435, 2), (19436, 2)])

/-- Fully split scalar CSR row 136895, above 217859. -/
theorem row_136895 : ordinaryPi (FullData.A.row (136895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217859) := ⟨Elkies28.K28Q005.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136895 : Fin 149155) 217859
    Elkies28.K28Q005.datum024.translatedRoot Elkies28.K28Q005.datum025.translatedRoot Elkies28.K28Q005.datum026.translatedRoot
    Elkies28.K28Q005.datum024.exponent Elkies28.K28Q005.datum025.exponent Elkies28.K28Q005.datum026.exponent
    Elkies28.K28Q005.datum024.root Elkies28.K28Q005.datum025.root Elkies28.K28Q005.datum026.root
    19441 19442 19443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum024 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum024 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum025 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum025 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum026 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum026 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136895) =
      [(19441, 2), (19442, 2), (19443, 2)])

/-- Fully split scalar CSR row 136896, above 217933. -/
theorem row_136896 : ordinaryPi (FullData.A.row (136896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217933) := ⟨Elkies28.K28Q005.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136896 : Fin 149155) 217933
    Elkies28.K28Q005.datum029.translatedRoot Elkies28.K28Q005.datum030.translatedRoot Elkies28.K28Q005.datum031.translatedRoot
    Elkies28.K28Q005.datum029.exponent Elkies28.K28Q005.datum030.exponent Elkies28.K28Q005.datum031.exponent
    Elkies28.K28Q005.datum029.root Elkies28.K28Q005.datum030.root Elkies28.K28Q005.datum031.root
    19446 19447 19448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum029 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum029 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum030 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum030 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum031 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum031 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136896) =
      [(19446, 2), (19447, 2), (19448, 2)])

/-- Fully split scalar CSR row 136897, above 217969. -/
theorem row_136897 : ordinaryPi (FullData.A.row (136897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217969) := ⟨Elkies28.K28Q005.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136897 : Fin 149155) 217969
    Elkies28.K28Q005.datum032.translatedRoot Elkies28.K28Q005.datum033.translatedRoot Elkies28.K28Q005.datum034.translatedRoot
    Elkies28.K28Q005.datum032.exponent Elkies28.K28Q005.datum033.exponent Elkies28.K28Q005.datum034.exponent
    Elkies28.K28Q005.datum032.root Elkies28.K28Q005.datum033.root Elkies28.K28Q005.datum034.root
    19449 19450 19451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum032 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum032 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum033 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum033 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum034 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum034 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136897) =
      [(19449, 2), (19450, 2), (19451, 2)])

/-- Fully split scalar CSR row 136898, above 217979. -/
theorem row_136898 : ordinaryPi (FullData.A.row (136898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 217979) := ⟨Elkies28.K28Q005.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136898 : Fin 149155) 217979
    Elkies28.K28Q005.datum035.translatedRoot Elkies28.K28Q005.datum036.translatedRoot Elkies28.K28Q005.datum037.translatedRoot
    Elkies28.K28Q005.datum035.exponent Elkies28.K28Q005.datum036.exponent Elkies28.K28Q005.datum037.exponent
    Elkies28.K28Q005.datum035.root Elkies28.K28Q005.datum036.root Elkies28.K28Q005.datum037.root
    19452 19453 19454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum035 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum035 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum036 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum036 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum037 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum037 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136898) =
      [(19452, 2), (19453, 2), (19454, 2)])

/-- Fully split scalar CSR row 136899, above 218003. -/
theorem row_136899 : ordinaryPi (FullData.A.row (136899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218003) := ⟨Elkies28.K28Q005.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136899 : Fin 149155) 218003
    Elkies28.K28Q005.datum038.translatedRoot Elkies28.K28Q005.datum039.translatedRoot Elkies28.K28Q005.datum040.translatedRoot
    Elkies28.K28Q005.datum038.exponent Elkies28.K28Q005.datum039.exponent Elkies28.K28Q005.datum040.exponent
    Elkies28.K28Q005.datum038.root Elkies28.K28Q005.datum039.root Elkies28.K28Q005.datum040.root
    19455 19456 19457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum038 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum038 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum038 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum039 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum039 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum040 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum040 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136899) =
      [(19455, 2), (19456, 2), (19457, 2)])

/-- Fully split scalar CSR row 136900, above 218077. -/
theorem row_136900 : ordinaryPi (FullData.A.row (136900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218077) := ⟨Elkies28.K28Q005.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136900 : Fin 149155) 218077
    Elkies28.K28Q005.datum043.translatedRoot Elkies28.K28Q005.datum044.translatedRoot Elkies28.K28Q005.datum045.translatedRoot
    Elkies28.K28Q005.datum043.exponent Elkies28.K28Q005.datum044.exponent Elkies28.K28Q005.datum045.exponent
    Elkies28.K28Q005.datum043.root Elkies28.K28Q005.datum044.root Elkies28.K28Q005.datum045.root
    19460 19461 19462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum043 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum043 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum044 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum044 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum045 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum045 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136900) =
      [(19460, 2), (19461, 2), (19462, 2)])

/-- Fully split scalar CSR row 136901, above 218131. -/
theorem row_136901 : ordinaryPi (FullData.A.row (136901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218131) := ⟨Elkies28.K28Q005.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136901 : Fin 149155) 218131
    Elkies28.K28Q005.datum049.translatedRoot Elkies28.K28Q005.datum050.translatedRoot Elkies28.K28Q005.datum051.translatedRoot
    Elkies28.K28Q005.datum049.exponent Elkies28.K28Q005.datum050.exponent Elkies28.K28Q005.datum051.exponent
    Elkies28.K28Q005.datum049.root Elkies28.K28Q005.datum050.root Elkies28.K28Q005.datum051.root
    19466 19467 19468
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum049 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum049 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum050 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum050 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum051 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum051 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum051 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19468, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136901) =
      [(19466, 2), (19467, 2), (19468, 2)])

/-- Fully split scalar CSR row 136902, above 218149. -/
theorem row_136902 : ordinaryPi (FullData.A.row (136902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218149) := ⟨Elkies28.K28Q005.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136902 : Fin 149155) 218149
    Elkies28.K28Q005.datum054.translatedRoot Elkies28.K28Q005.datum055.translatedRoot Elkies28.K28Q005.datum056.translatedRoot
    Elkies28.K28Q005.datum054.exponent Elkies28.K28Q005.datum055.exponent Elkies28.K28Q005.datum056.exponent
    Elkies28.K28Q005.datum054.root Elkies28.K28Q005.datum055.root Elkies28.K28Q005.datum056.root
    19471 19472 19473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum054 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum054 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum055 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum055 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum056 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum056 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136902) =
      [(19471, 2), (19472, 2), (19473, 2)])

/-- Fully split scalar CSR row 136903, above 218371. -/
theorem row_136903 : ordinaryPi (FullData.A.row (136903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218371) := ⟨Elkies28.K28Q005.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136903 : Fin 149155) 218371
    Elkies28.K28Q005.datum061.translatedRoot Elkies28.K28Q005.datum062.translatedRoot Elkies28.K28Q005.datum063.translatedRoot
    Elkies28.K28Q005.datum061.exponent Elkies28.K28Q005.datum062.exponent Elkies28.K28Q005.datum063.exponent
    Elkies28.K28Q005.datum061.root Elkies28.K28Q005.datum062.root Elkies28.K28Q005.datum063.root
    19478 19479 19480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum061 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum061 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum062 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum062 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum063 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum063 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136903) =
      [(19478, 2), (19479, 2), (19480, 2)])

/-- Fully split scalar CSR row 136904, above 218401. -/
theorem row_136904 : ordinaryPi (FullData.A.row (136904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218401) := ⟨Elkies28.K28Q005.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136904 : Fin 149155) 218401
    Elkies28.K28Q005.datum064.translatedRoot Elkies28.K28Q005.datum065.translatedRoot Elkies28.K28Q005.datum066.translatedRoot
    Elkies28.K28Q005.datum064.exponent Elkies28.K28Q005.datum065.exponent Elkies28.K28Q005.datum066.exponent
    Elkies28.K28Q005.datum064.root Elkies28.K28Q005.datum065.root Elkies28.K28Q005.datum066.root
    19481 19482 19483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum064 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum064 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum065 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum065 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum066 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum066 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136904) =
      [(19481, 2), (19482, 2), (19483, 2)])

/-- Fully split scalar CSR row 136905, above 218417. -/
theorem row_136905 : ordinaryPi (FullData.A.row (136905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218417) := ⟨Elkies28.K28Q005.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136905 : Fin 149155) 218417
    Elkies28.K28Q005.datum067.translatedRoot Elkies28.K28Q005.datum068.translatedRoot Elkies28.K28Q005.datum069.translatedRoot
    Elkies28.K28Q005.datum067.exponent Elkies28.K28Q005.datum068.exponent Elkies28.K28Q005.datum069.exponent
    Elkies28.K28Q005.datum067.root Elkies28.K28Q005.datum068.root Elkies28.K28Q005.datum069.root
    19484 19485 19486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum067 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum067 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum068 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum068 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum069 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum069 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136905) =
      [(19484, 2), (19485, 2), (19486, 2)])

/-- Fully split scalar CSR row 136906, above 218437. -/
theorem row_136906 : ordinaryPi (FullData.A.row (136906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218437) := ⟨Elkies28.K28Q005.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136906 : Fin 149155) 218437
    Elkies28.K28Q005.datum070.translatedRoot Elkies28.K28Q005.datum071.translatedRoot Elkies28.K28Q005.datum072.translatedRoot
    Elkies28.K28Q005.datum070.exponent Elkies28.K28Q005.datum071.exponent Elkies28.K28Q005.datum072.exponent
    Elkies28.K28Q005.datum070.root Elkies28.K28Q005.datum071.root Elkies28.K28Q005.datum072.root
    19487 19488 19489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum070 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum070 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum071 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum071 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum072 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum072 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136906) =
      [(19487, 2), (19488, 2), (19489, 2)])

/-- Fully split scalar CSR row 136907, above 218513. -/
theorem row_136907 : ordinaryPi (FullData.A.row (136907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218513) := ⟨Elkies28.K28Q005.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136907 : Fin 149155) 218513
    Elkies28.K28Q005.datum077.translatedRoot Elkies28.K28Q005.datum078.translatedRoot Elkies28.K28Q005.datum079.translatedRoot
    Elkies28.K28Q005.datum077.exponent Elkies28.K28Q005.datum078.exponent Elkies28.K28Q005.datum079.exponent
    Elkies28.K28Q005.datum077.root Elkies28.K28Q005.datum078.root Elkies28.K28Q005.datum079.root
    19494 19495 19496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum077 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum077 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum077 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum078 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum078 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum079 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum079 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136907) =
      [(19494, 2), (19495, 2), (19496, 2)])

/-- Fully split scalar CSR row 136908, above 218527. -/
theorem row_136908 : ordinaryPi (FullData.A.row (136908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218527) := ⟨Elkies28.K28Q005.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136908 : Fin 149155) 218527
    Elkies28.K28Q005.datum081.translatedRoot Elkies28.K28Q005.datum082.translatedRoot Elkies28.K28Q005.datum083.translatedRoot
    Elkies28.K28Q005.datum081.exponent Elkies28.K28Q005.datum082.exponent Elkies28.K28Q005.datum083.exponent
    Elkies28.K28Q005.datum081.root Elkies28.K28Q005.datum082.root Elkies28.K28Q005.datum083.root
    19498 19499 19500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum081 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum081 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum081 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum082 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum082 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum083 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum083 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136908) =
      [(19498, 2), (19499, 2), (19500, 2)])

/-- Fully split scalar CSR row 136909, above 218591. -/
theorem row_136909 : ordinaryPi (FullData.A.row (136909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218591) := ⟨Elkies28.K28Q005.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136909 : Fin 149155) 218591
    Elkies28.K28Q005.datum088.translatedRoot Elkies28.K28Q005.datum089.translatedRoot Elkies28.K28Q005.datum090.translatedRoot
    Elkies28.K28Q005.datum088.exponent Elkies28.K28Q005.datum089.exponent Elkies28.K28Q005.datum090.exponent
    Elkies28.K28Q005.datum088.root Elkies28.K28Q005.datum089.root Elkies28.K28Q005.datum090.root
    19505 19506 19507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum088 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum088 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum089 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum089 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum089 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum090 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum090 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136909) =
      [(19505, 2), (19506, 2), (19507, 2)])

/-- Fully split scalar CSR row 136910, above 218651. -/
theorem row_136910 : ordinaryPi (FullData.A.row (136910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218651) := ⟨Elkies28.K28Q005.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136910 : Fin 149155) 218651
    Elkies28.K28Q005.datum096.translatedRoot Elkies28.K28Q005.datum097.translatedRoot Elkies28.K28Q005.datum098.translatedRoot
    Elkies28.K28Q005.datum096.exponent Elkies28.K28Q005.datum097.exponent Elkies28.K28Q005.datum098.exponent
    Elkies28.K28Q005.datum096.root Elkies28.K28Q005.datum097.root Elkies28.K28Q005.datum098.root
    19513 19514 19515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum096 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum096 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum097 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum097 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum098 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum098 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136910) =
      [(19513, 2), (19514, 2), (19515, 2)])

/-- Fully split scalar CSR row 136911, above 218749. -/
theorem row_136911 : ordinaryPi (FullData.A.row (136911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218749) := ⟨Elkies28.K28Q005.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136911 : Fin 149155) 218749
    Elkies28.K28Q005.datum104.translatedRoot Elkies28.K28Q005.datum105.translatedRoot Elkies28.K28Q005.datum106.translatedRoot
    Elkies28.K28Q005.datum104.exponent Elkies28.K28Q005.datum105.exponent Elkies28.K28Q005.datum106.exponent
    Elkies28.K28Q005.datum104.root Elkies28.K28Q005.datum105.root Elkies28.K28Q005.datum106.root
    19521 19522 19523
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum104 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum104 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum105 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum105 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum106 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum106 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19523, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136911) =
      [(19521, 2), (19522, 2), (19523, 2)])

/-- Fully split scalar CSR row 136912, above 218761. -/
theorem row_136912 : ordinaryPi (FullData.A.row (136912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218761) := ⟨Elkies28.K28Q005.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136912 : Fin 149155) 218761
    Elkies28.K28Q005.datum107.translatedRoot Elkies28.K28Q005.datum108.translatedRoot Elkies28.K28Q005.datum109.translatedRoot
    Elkies28.K28Q005.datum107.exponent Elkies28.K28Q005.datum108.exponent Elkies28.K28Q005.datum109.exponent
    Elkies28.K28Q005.datum107.root Elkies28.K28Q005.datum108.root Elkies28.K28Q005.datum109.root
    19524 19525 19526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum107 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum107 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum108 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum108 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum109 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum109 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136912) =
      [(19524, 2), (19525, 2), (19526, 2)])

/-- Fully split scalar CSR row 136913, above 218969. -/
theorem row_136913 : ordinaryPi (FullData.A.row (136913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218969) := ⟨Elkies28.K28Q005.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136913 : Fin 149155) 218969
    Elkies28.K28Q005.datum116.translatedRoot Elkies28.K28Q005.datum117.translatedRoot Elkies28.K28Q005.datum118.translatedRoot
    Elkies28.K28Q005.datum116.exponent Elkies28.K28Q005.datum117.exponent Elkies28.K28Q005.datum118.exponent
    Elkies28.K28Q005.datum116.root Elkies28.K28Q005.datum117.root Elkies28.K28Q005.datum118.root
    19533 19534 19535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum116 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum116 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum117 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum117 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum118 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum118 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136913) =
      [(19533, 2), (19534, 2), (19535, 2)])

/-- Fully split scalar CSR row 136914, above 218987. -/
theorem row_136914 : ordinaryPi (FullData.A.row (136914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218987) := ⟨Elkies28.K28Q005.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136914 : Fin 149155) 218987
    Elkies28.K28Q005.datum119.translatedRoot Elkies28.K28Q005.datum120.translatedRoot Elkies28.K28Q005.datum121.translatedRoot
    Elkies28.K28Q005.datum119.exponent Elkies28.K28Q005.datum120.exponent Elkies28.K28Q005.datum121.exponent
    Elkies28.K28Q005.datum119.root Elkies28.K28Q005.datum120.root Elkies28.K28Q005.datum121.root
    19536 19537 19538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum119 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum119 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum120 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum120 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum120 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum121 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum121 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum121 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136914) =
      [(19536, 2), (19537, 2), (19538, 2)])

/-- Fully split scalar CSR row 136915, above 218993. -/
theorem row_136915 : ordinaryPi (FullData.A.row (136915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 218993) := ⟨Elkies28.K28Q005.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136915 : Fin 149155) 218993
    Elkies28.K28Q005.datum123.translatedRoot Elkies28.K28Q005.datum124.translatedRoot Elkies28.K28Q005.datum125.translatedRoot
    Elkies28.K28Q005.datum123.exponent Elkies28.K28Q005.datum124.exponent Elkies28.K28Q005.datum125.exponent
    Elkies28.K28Q005.datum123.root Elkies28.K28Q005.datum124.root Elkies28.K28Q005.datum125.root
    19540 19541 19542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum123 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum123 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum123 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum124 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum124 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum125 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum125 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136915) =
      [(19540, 2), (19541, 2), (19542, 2)])

/-- Fully split scalar CSR row 136916, above 219083. -/
theorem row_136916 : ordinaryPi (FullData.A.row (136916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219083) := ⟨Elkies28.K28Q005.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136916 : Fin 149155) 219083
    Elkies28.K28Q005.datum130.translatedRoot Elkies28.K28Q005.datum131.translatedRoot Elkies28.K28Q005.datum132.translatedRoot
    Elkies28.K28Q005.datum130.exponent Elkies28.K28Q005.datum131.exponent Elkies28.K28Q005.datum132.exponent
    Elkies28.K28Q005.datum130.root Elkies28.K28Q005.datum131.root Elkies28.K28Q005.datum132.root
    19547 19548 19549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum130 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum130 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum131 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum131 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum132 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum132 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136916) =
      [(19547, 2), (19548, 2), (19549, 2)])

/-- Fully split scalar CSR row 136917, above 219277. -/
theorem row_136917 : ordinaryPi (FullData.A.row (136917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219277) := ⟨Elkies28.K28Q005.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136917 : Fin 149155) 219277
    Elkies28.K28Q005.datum136.translatedRoot Elkies28.K28Q005.datum137.translatedRoot Elkies28.K28Q005.datum138.translatedRoot
    Elkies28.K28Q005.datum136.exponent Elkies28.K28Q005.datum137.exponent Elkies28.K28Q005.datum138.exponent
    Elkies28.K28Q005.datum136.root Elkies28.K28Q005.datum137.root Elkies28.K28Q005.datum138.root
    19553 19554 19555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum136 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum136 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum137 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum137 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum138 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum138 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136917) =
      [(19553, 2), (19554, 2), (19555, 2)])

/-- Fully split scalar CSR row 136918, above 219293. -/
theorem row_136918 : ordinaryPi (FullData.A.row (136918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219293) := ⟨Elkies28.K28Q005.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136918 : Fin 149155) 219293
    Elkies28.K28Q005.datum140.translatedRoot Elkies28.K28Q005.datum141.translatedRoot Elkies28.K28Q005.datum142.translatedRoot
    Elkies28.K28Q005.datum140.exponent Elkies28.K28Q005.datum141.exponent Elkies28.K28Q005.datum142.exponent
    Elkies28.K28Q005.datum140.root Elkies28.K28Q005.datum141.root Elkies28.K28Q005.datum142.root
    19557 19558 19559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum140 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum140 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum141 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum141 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum142 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum142 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136918) =
      [(19557, 2), (19558, 2), (19559, 2)])

/-- Fully split scalar CSR row 136919, above 219371. -/
theorem row_136919 : ordinaryPi (FullData.A.row (136919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219371) := ⟨Elkies28.K28Q005.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136919 : Fin 149155) 219371
    Elkies28.K28Q005.datum146.translatedRoot Elkies28.K28Q005.datum147.translatedRoot Elkies28.K28Q005.datum148.translatedRoot
    Elkies28.K28Q005.datum146.exponent Elkies28.K28Q005.datum147.exponent Elkies28.K28Q005.datum148.exponent
    Elkies28.K28Q005.datum146.root Elkies28.K28Q005.datum147.root Elkies28.K28Q005.datum148.root
    19563 19564 19565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum146 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum146 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum147 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum147 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum148 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum148 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136919) =
      [(19563, 2), (19564, 2), (19565, 2)])

/-- Fully split scalar CSR row 136920, above 219503. -/
theorem row_136920 : ordinaryPi (FullData.A.row (136920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219503) := ⟨Elkies28.K28Q005.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136920 : Fin 149155) 219503
    Elkies28.K28Q005.datum156.translatedRoot Elkies28.K28Q005.datum157.translatedRoot Elkies28.K28Q005.datum158.translatedRoot
    Elkies28.K28Q005.datum156.exponent Elkies28.K28Q005.datum157.exponent Elkies28.K28Q005.datum158.exponent
    Elkies28.K28Q005.datum156.root Elkies28.K28Q005.datum157.root Elkies28.K28Q005.datum158.root
    19573 19574 19575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum156 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum156 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum157 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum157 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum158 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum158 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136920) =
      [(19573, 2), (19574, 2), (19575, 2)])

/-- Fully split scalar CSR row 136921, above 219517. -/
theorem row_136921 : ordinaryPi (FullData.A.row (136921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219517) := ⟨Elkies28.K28Q005.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136921 : Fin 149155) 219517
    Elkies28.K28Q005.datum159.translatedRoot Elkies28.K28Q005.datum160.translatedRoot Elkies28.K28Q005.datum161.translatedRoot
    Elkies28.K28Q005.datum159.exponent Elkies28.K28Q005.datum160.exponent Elkies28.K28Q005.datum161.exponent
    Elkies28.K28Q005.datum159.root Elkies28.K28Q005.datum160.root Elkies28.K28Q005.datum161.root
    19576 19577 19578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum159 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum159 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum160 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum160 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum161 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum161 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136921) =
      [(19576, 2), (19577, 2), (19578, 2)])

/-- Fully split scalar CSR row 136922, above 219577. -/
theorem row_136922 : ordinaryPi (FullData.A.row (136922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219577) := ⟨Elkies28.K28Q005.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136922 : Fin 149155) 219577
    Elkies28.K28Q005.datum164.translatedRoot Elkies28.K28Q005.datum165.translatedRoot Elkies28.K28Q005.datum166.translatedRoot
    Elkies28.K28Q005.datum164.exponent Elkies28.K28Q005.datum165.exponent Elkies28.K28Q005.datum166.exponent
    Elkies28.K28Q005.datum164.root Elkies28.K28Q005.datum165.root Elkies28.K28Q005.datum166.root
    19581 19582 19583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum164 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum164 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum165 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum165 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum166 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum166 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136922) =
      [(19581, 2), (19582, 2), (19583, 2)])

/-- Fully split scalar CSR row 136923, above 219683. -/
theorem row_136923 : ordinaryPi (FullData.A.row (136923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219683) := ⟨Elkies28.K28Q005.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136923 : Fin 149155) 219683
    Elkies28.K28Q005.datum173.translatedRoot Elkies28.K28Q005.datum174.translatedRoot Elkies28.K28Q005.datum175.translatedRoot
    Elkies28.K28Q005.datum173.exponent Elkies28.K28Q005.datum174.exponent Elkies28.K28Q005.datum175.exponent
    Elkies28.K28Q005.datum173.root Elkies28.K28Q005.datum174.root Elkies28.K28Q005.datum175.root
    19590 19591 19592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum173 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum173 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum174 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum174 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum175 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum175 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136923) =
      [(19590, 2), (19591, 2), (19592, 2)])

/-- Fully split scalar CSR row 136924, above 219757. -/
theorem row_136924 : ordinaryPi (FullData.A.row (136924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219757) := ⟨Elkies28.K28Q005.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136924 : Fin 149155) 219757
    Elkies28.K28Q005.datum181.translatedRoot Elkies28.K28Q005.datum182.translatedRoot Elkies28.K28Q005.datum183.translatedRoot
    Elkies28.K28Q005.datum181.exponent Elkies28.K28Q005.datum182.exponent Elkies28.K28Q005.datum183.exponent
    Elkies28.K28Q005.datum181.root Elkies28.K28Q005.datum182.root Elkies28.K28Q005.datum183.root
    19598 19599 19600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum181 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum181 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum182 ∈ Elkies28.K28C097.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum182 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum183 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum183 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136924) =
      [(19598, 2), (19599, 2), (19600, 2)])

/-- Fully split scalar CSR row 136925, above 219767. -/
theorem row_136925 : ordinaryPi (FullData.A.row (136925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219767) := ⟨Elkies28.K28Q005.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136925 : Fin 149155) 219767
    Elkies28.K28Q005.datum186.translatedRoot Elkies28.K28Q005.datum187.translatedRoot Elkies28.K28Q005.datum188.translatedRoot
    Elkies28.K28Q005.datum186.exponent Elkies28.K28Q005.datum187.exponent Elkies28.K28Q005.datum188.exponent
    Elkies28.K28Q005.datum186.root Elkies28.K28Q005.datum187.root Elkies28.K28Q005.datum188.root
    19603 19604 19605
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum186 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum186 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum187 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum187 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum188 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum188 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19605, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136925) =
      [(19603, 2), (19604, 2), (19605, 2)])

/-- Fully split scalar CSR row 136926, above 219809. -/
theorem row_136926 : ordinaryPi (FullData.A.row (136926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219809) := ⟨Elkies28.K28Q005.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136926 : Fin 149155) 219809
    Elkies28.K28Q005.datum191.translatedRoot Elkies28.K28Q005.datum192.translatedRoot Elkies28.K28Q005.datum193.translatedRoot
    Elkies28.K28Q005.datum191.exponent Elkies28.K28Q005.datum192.exponent Elkies28.K28Q005.datum193.exponent
    Elkies28.K28Q005.datum191.root Elkies28.K28Q005.datum192.root Elkies28.K28Q005.datum193.root
    19608 19609 19610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum191 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum191 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum192 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum192 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum193 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum193 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136926) =
      [(19608, 2), (19609, 2), (19610, 2)])

/-- Fully split scalar CSR row 136927, above 219881. -/
theorem row_136927 : ordinaryPi (FullData.A.row (136927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219881) := ⟨Elkies28.K28Q005.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136927 : Fin 149155) 219881
    Elkies28.K28Q005.datum197.translatedRoot Elkies28.K28Q005.datum198.translatedRoot Elkies28.K28Q005.datum199.translatedRoot
    Elkies28.K28Q005.datum197.exponent Elkies28.K28Q005.datum198.exponent Elkies28.K28Q005.datum199.exponent
    Elkies28.K28Q005.datum197.root Elkies28.K28Q005.datum198.root Elkies28.K28Q005.datum199.root
    19614 19615 19616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum197 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum197 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum198 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum198 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum199 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum199 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136927) =
      [(19614, 2), (19615, 2), (19616, 2)])

/-- Fully split scalar CSR row 136928, above 219971. -/
theorem row_136928 : ordinaryPi (FullData.A.row (136928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 219971) := ⟨Elkies28.K28Q005.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136928 : Fin 149155) 219971
    Elkies28.K28Q005.datum209.translatedRoot Elkies28.K28Q005.datum210.translatedRoot Elkies28.K28Q005.datum211.translatedRoot
    Elkies28.K28Q005.datum209.exponent Elkies28.K28Q005.datum210.exponent Elkies28.K28Q005.datum211.exponent
    Elkies28.K28Q005.datum209.root Elkies28.K28Q005.datum210.root Elkies28.K28Q005.datum211.root
    19626 19627 19628
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum209 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum209 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum209 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum210 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum210 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum210 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum211 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum211 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum211 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19628, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136928) =
      [(19626, 2), (19627, 2), (19628, 2)])

/-- Fully split scalar CSR row 136929, above 220063. -/
theorem row_136929 : ordinaryPi (FullData.A.row (136929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 220063) := ⟨Elkies28.K28Q005.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136929 : Fin 149155) 220063
    Elkies28.K28Q005.datum217.translatedRoot Elkies28.K28Q005.datum218.translatedRoot Elkies28.K28Q005.datum219.translatedRoot
    Elkies28.K28Q005.datum217.exponent Elkies28.K28Q005.datum218.exponent Elkies28.K28Q005.datum219.exponent
    Elkies28.K28Q005.datum217.root Elkies28.K28Q005.datum218.root Elkies28.K28Q005.datum219.root
    19634 19635 19636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum217 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum217 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum217 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum218 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum218 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum218 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum219 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum219 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136929) =
      [(19634, 2), (19635, 2), (19636, 2)])

/-- Fully split scalar CSR row 136930, above 220291. -/
theorem row_136930 : ordinaryPi (FullData.A.row (136930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 220291) := ⟨Elkies28.K28Q005.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136930 : Fin 149155) 220291
    Elkies28.K28Q005.datum224.translatedRoot Elkies28.K28Q005.datum225.translatedRoot Elkies28.K28Q005.datum226.translatedRoot
    Elkies28.K28Q005.datum224.exponent Elkies28.K28Q005.datum225.exponent Elkies28.K28Q005.datum226.exponent
    Elkies28.K28Q005.datum224.root Elkies28.K28Q005.datum225.root Elkies28.K28Q005.datum226.root
    19641 19642 19643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum224 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum224 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum225 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum225 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum225 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum226 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum226 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum226 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136930) =
      [(19641, 2), (19642, 2), (19643, 2)])

/-- Fully split scalar CSR row 136931, above 220373. -/
theorem row_136931 : ordinaryPi (FullData.A.row (136931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 220373) := ⟨Elkies28.K28Q005.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136931 : Fin 149155) 220373
    Elkies28.K28Q005.datum232.translatedRoot Elkies28.K28Q005.datum233.translatedRoot Elkies28.K28Q005.datum234.translatedRoot
    Elkies28.K28Q005.datum232.exponent Elkies28.K28Q005.datum233.exponent Elkies28.K28Q005.datum234.exponent
    Elkies28.K28Q005.datum232.root Elkies28.K28Q005.datum233.root Elkies28.K28Q005.datum234.root
    19649 19650 19651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum232 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum232 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum232 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum233 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum233 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum233 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum234 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum234 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum234 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136931) =
      [(19649, 2), (19650, 2), (19651, 2)])

/-- Fully split scalar CSR row 136932, above 220471. -/
theorem row_136932 : ordinaryPi (FullData.A.row (136932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 220471) := ⟨Elkies28.K28Q005.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136932 : Fin 149155) 220471
    Elkies28.K28Q005.datum239.translatedRoot Elkies28.K28Q005.datum240.translatedRoot Elkies28.K28Q005.datum241.translatedRoot
    Elkies28.K28Q005.datum239.exponent Elkies28.K28Q005.datum240.exponent Elkies28.K28Q005.datum241.exponent
    Elkies28.K28Q005.datum239.root Elkies28.K28Q005.datum240.root Elkies28.K28Q005.datum241.root
    19656 19657 19658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum239 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum239 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum239 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum240 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum240 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum240 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum241 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum241 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum241 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136932) =
      [(19656, 2), (19657, 2), (19658, 2)])

/-- Fully split scalar CSR row 136933, above 220589. -/
theorem row_136933 : ordinaryPi (FullData.A.row (136933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 220589) := ⟨Elkies28.K28Q005.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136933 : Fin 149155) 220589
    Elkies28.K28Q005.datum246.translatedRoot Elkies28.K28Q005.datum247.translatedRoot Elkies28.K28Q005.datum248.translatedRoot
    Elkies28.K28Q005.datum246.exponent Elkies28.K28Q005.datum247.exponent Elkies28.K28Q005.datum248.exponent
    Elkies28.K28Q005.datum246.root Elkies28.K28Q005.datum247.root Elkies28.K28Q005.datum248.root
    19663 19664 19665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum246 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum246 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum246 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum247 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum247 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum247 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum248 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum248 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum248 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136933) =
      [(19663, 2), (19664, 2), (19665, 2)])

/-- Fully split scalar CSR row 136934, above 220613. -/
theorem row_136934 : ordinaryPi (FullData.A.row (136934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 220613) := ⟨Elkies28.K28Q005.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136934 : Fin 149155) 220613
    Elkies28.K28Q005.datum249.translatedRoot Elkies28.K28Q005.datum250.translatedRoot Elkies28.K28Q005.datum251.translatedRoot
    Elkies28.K28Q005.datum249.exponent Elkies28.K28Q005.datum250.exponent Elkies28.K28Q005.datum251.exponent
    Elkies28.K28Q005.datum249.root Elkies28.K28Q005.datum250.root Elkies28.K28Q005.datum251.root
    19666 19667 19668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum249 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum249 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum249 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum250 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum250 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum250 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum251 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum251 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136934) =
      [(19666, 2), (19667, 2), (19668, 2)])

/-- Fully split scalar CSR row 136935, above 220663. -/
theorem row_136935 : ordinaryPi (FullData.A.row (136935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 220663) := ⟨Elkies28.K28Q005.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136935 : Fin 149155) 220663
    Elkies28.K28Q005.datum252.translatedRoot Elkies28.K28Q005.datum253.translatedRoot Elkies28.K28Q005.datum254.translatedRoot
    Elkies28.K28Q005.datum252.exponent Elkies28.K28Q005.datum253.exponent Elkies28.K28Q005.datum254.exponent
    Elkies28.K28Q005.datum252.root Elkies28.K28Q005.datum253.root Elkies28.K28Q005.datum254.root
    19669 19670 19671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum252 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum252 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum253 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum253 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum254 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum254 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum254 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136935) =
      [(19669, 2), (19670, 2), (19671, 2)])

/-- Fully split scalar CSR row 136936, above 220709. -/
theorem row_136936 : ordinaryPi (FullData.A.row (136936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 220709) := ⟨Elkies28.K28Q005.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136936 : Fin 149155) 220709
    Elkies28.K28Q005.datum259.translatedRoot Elkies28.K28Q005.datum260.translatedRoot Elkies28.K28Q005.datum261.translatedRoot
    Elkies28.K28Q005.datum259.exponent Elkies28.K28Q005.datum260.exponent Elkies28.K28Q005.datum261.exponent
    Elkies28.K28Q005.datum259.root Elkies28.K28Q005.datum260.root Elkies28.K28Q005.datum261.root
    19676 19677 19678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum259 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum259 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum259 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum260 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum260 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum260 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum261 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum261 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136936) =
      [(19676, 2), (19677, 2), (19678, 2)])

/-- Fully split scalar CSR row 136937, above 220721. -/
theorem row_136937 : ordinaryPi (FullData.A.row (136937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 220721) := ⟨Elkies28.K28Q005.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136937 : Fin 149155) 220721
    Elkies28.K28Q005.datum262.translatedRoot Elkies28.K28Q005.datum263.translatedRoot Elkies28.K28Q005.datum264.translatedRoot
    Elkies28.K28Q005.datum262.exponent Elkies28.K28Q005.datum263.exponent Elkies28.K28Q005.datum264.exponent
    Elkies28.K28Q005.datum262.root Elkies28.K28Q005.datum263.root Elkies28.K28Q005.datum264.root
    19679 19680 19681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum262 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum262 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum262 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum263 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum263 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum264 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum264 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136937) =
      [(19679, 2), (19680, 2), (19681, 2)])

/-- Fully split scalar CSR row 136938, above 220747. -/
theorem row_136938 : ordinaryPi (FullData.A.row (136938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 220747) := ⟨Elkies28.K28Q005.datum265.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136938 : Fin 149155) 220747
    Elkies28.K28Q005.datum265.translatedRoot Elkies28.K28Q005.datum266.translatedRoot Elkies28.K28Q005.datum267.translatedRoot
    Elkies28.K28Q005.datum265.exponent Elkies28.K28Q005.datum266.exponent Elkies28.K28Q005.datum267.exponent
    Elkies28.K28Q005.datum265.root Elkies28.K28Q005.datum266.root Elkies28.K28Q005.datum267.root
    19682 19683 19684
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum265 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum265 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum266 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum266 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum267 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum267 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum267 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19684, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136938) =
      [(19682, 2), (19683, 2), (19684, 2)])

/-- Fully split scalar CSR row 136939, above 220877. -/
theorem row_136939 : ordinaryPi (FullData.A.row (136939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 220877) := ⟨Elkies28.K28Q005.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136939 : Fin 149155) 220877
    Elkies28.K28Q005.datum274.translatedRoot Elkies28.K28Q005.datum275.translatedRoot Elkies28.K28Q005.datum276.translatedRoot
    Elkies28.K28Q005.datum274.exponent Elkies28.K28Q005.datum275.exponent Elkies28.K28Q005.datum276.exponent
    Elkies28.K28Q005.datum274.root Elkies28.K28Q005.datum275.root Elkies28.K28Q005.datum276.root
    19691 19692 19693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum274 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum274 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum274 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum275 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum275 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum275 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum276 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum276 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136939) =
      [(19691, 2), (19692, 2), (19693, 2)])

/-- Fully split scalar CSR row 136940, above 220889. -/
theorem row_136940 : ordinaryPi (FullData.A.row (136940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 220889) := ⟨Elkies28.K28Q005.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136940 : Fin 149155) 220889
    Elkies28.K28Q005.datum278.translatedRoot Elkies28.K28Q005.datum279.translatedRoot Elkies28.K28Q005.datum280.translatedRoot
    Elkies28.K28Q005.datum278.exponent Elkies28.K28Q005.datum279.exponent Elkies28.K28Q005.datum280.exponent
    Elkies28.K28Q005.datum278.root Elkies28.K28Q005.datum279.root Elkies28.K28Q005.datum280.root
    19695 19696 19697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum278 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum278 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum278 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum279 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum279 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum279 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum280 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum280 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum280 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136940) =
      [(19695, 2), (19696, 2), (19697, 2)])

/-- Fully split scalar CSR row 136941, above 221021. -/
theorem row_136941 : ordinaryPi (FullData.A.row (136941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 221021) := ⟨Elkies28.K28Q005.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136941 : Fin 149155) 221021
    Elkies28.K28Q005.datum286.translatedRoot Elkies28.K28Q005.datum287.translatedRoot Elkies28.K28Q005.datum288.translatedRoot
    Elkies28.K28Q005.datum286.exponent Elkies28.K28Q005.datum287.exponent Elkies28.K28Q005.datum288.exponent
    Elkies28.K28Q005.datum286.root Elkies28.K28Q005.datum287.root Elkies28.K28Q005.datum288.root
    19703 19704 19705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum286 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum286 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum286 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum287 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum287 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum287 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum288 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum288 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum288 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136941) =
      [(19703, 2), (19704, 2), (19705, 2)])

/-- Fully split scalar CSR row 136942, above 221171. -/
theorem row_136942 : ordinaryPi (FullData.A.row (136942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 221171) := ⟨Elkies28.K28Q005.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136942 : Fin 149155) 221171
    Elkies28.K28Q005.datum293.translatedRoot Elkies28.K28Q005.datum294.translatedRoot Elkies28.K28Q005.datum295.translatedRoot
    Elkies28.K28Q005.datum293.exponent Elkies28.K28Q005.datum294.exponent Elkies28.K28Q005.datum295.exponent
    Elkies28.K28Q005.datum293.root Elkies28.K28Q005.datum294.root Elkies28.K28Q005.datum295.root
    19710 19711 19712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum293 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum293 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum293 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum294 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum294 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum294 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum295 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum295 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum295 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136942) =
      [(19710, 2), (19711, 2), (19712, 2)])

/-- Fully split scalar CSR row 136943, above 221197. -/
theorem row_136943 : ordinaryPi (FullData.A.row (136943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 221197) := ⟨Elkies28.K28Q005.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136943 : Fin 149155) 221197
    Elkies28.K28Q005.datum297.translatedRoot Elkies28.K28Q005.datum298.translatedRoot Elkies28.K28Q005.datum299.translatedRoot
    Elkies28.K28Q005.datum297.exponent Elkies28.K28Q005.datum298.exponent Elkies28.K28Q005.datum299.exponent
    Elkies28.K28Q005.datum297.root Elkies28.K28Q005.datum298.root Elkies28.K28Q005.datum299.root
    19714 19715 19716
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum297 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum297 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum297 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum298 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum298 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum299 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum299 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19716, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136943) =
      [(19714, 2), (19715, 2), (19716, 2)])

/-- Fully split scalar CSR row 136944, above 221219. -/
theorem row_136944 : ordinaryPi (FullData.A.row (136944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 221219) := ⟨Elkies28.K28Q005.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136944 : Fin 149155) 221219
    Elkies28.K28Q005.datum301.translatedRoot Elkies28.K28Q005.datum302.translatedRoot Elkies28.K28Q005.datum303.translatedRoot
    Elkies28.K28Q005.datum301.exponent Elkies28.K28Q005.datum302.exponent Elkies28.K28Q005.datum303.exponent
    Elkies28.K28Q005.datum301.root Elkies28.K28Q005.datum302.root Elkies28.K28Q005.datum303.root
    19718 19719 19720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum301 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum301 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum301 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum302 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum302 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum303 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum303 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum303 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136944) =
      [(19718, 2), (19719, 2), (19720, 2)])

/-- Fully split scalar CSR row 136945, above 221261. -/
theorem row_136945 : ordinaryPi (FullData.A.row (136945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 221261) := ⟨Elkies28.K28Q005.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136945 : Fin 149155) 221261
    Elkies28.K28Q005.datum307.translatedRoot Elkies28.K28Q005.datum308.translatedRoot Elkies28.K28Q005.datum309.translatedRoot
    Elkies28.K28Q005.datum307.exponent Elkies28.K28Q005.datum308.exponent Elkies28.K28Q005.datum309.exponent
    Elkies28.K28Q005.datum307.root Elkies28.K28Q005.datum308.root Elkies28.K28Q005.datum309.root
    19724 19725 19726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum307 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum307 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum308 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum308 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum308 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum309 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum309 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum309 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136945) =
      [(19724, 2), (19725, 2), (19726, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
