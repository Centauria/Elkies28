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
/-- Fully split scalar CSR row 140146, above 466909. -/
theorem row_140146 : ordinaryPi (FullData.A.row (140146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 466909) := ⟨Elkies28.K28Q053.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140146 : Fin 149155) 466909
    Elkies28.K28Q053.datum281.translatedRoot Elkies28.K28Q053.datum282.translatedRoot Elkies28.K28Q053.datum283.translatedRoot
    Elkies28.K28Q053.datum281.exponent Elkies28.K28Q053.datum282.exponent Elkies28.K28Q053.datum283.exponent
    Elkies28.K28Q053.datum281.root Elkies28.K28Q053.datum282.root Elkies28.K28Q053.datum283.root
    38898 38899 38900
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum281 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum281 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum281 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum282 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum282 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum282 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum283 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum283 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum283 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38900, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140146) =
      [(38898, 2), (38899, 2), (38900, 2)])

/-- Fully split scalar CSR row 140147, above 466957. -/
theorem row_140147 : ordinaryPi (FullData.A.row (140147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 466957) := ⟨Elkies28.K28Q053.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140147 : Fin 149155) 466957
    Elkies28.K28Q053.datum286.translatedRoot Elkies28.K28Q053.datum287.translatedRoot Elkies28.K28Q053.datum288.translatedRoot
    Elkies28.K28Q053.datum286.exponent Elkies28.K28Q053.datum287.exponent Elkies28.K28Q053.datum288.exponent
    Elkies28.K28Q053.datum286.root Elkies28.K28Q053.datum287.root Elkies28.K28Q053.datum288.root
    38903 38904 38905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum286 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum286 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum287 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum287 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum288 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum288 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140147) =
      [(38903, 2), (38904, 2), (38905, 2)])

/-- Fully split scalar CSR row 140148, above 467119. -/
theorem row_140148 : ordinaryPi (FullData.A.row (140148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467119) := ⟨Elkies28.K28Q053.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140148 : Fin 149155) 467119
    Elkies28.K28Q053.datum293.translatedRoot Elkies28.K28Q053.datum294.translatedRoot Elkies28.K28Q053.datum295.translatedRoot
    Elkies28.K28Q053.datum293.exponent Elkies28.K28Q053.datum294.exponent Elkies28.K28Q053.datum295.exponent
    Elkies28.K28Q053.datum293.root Elkies28.K28Q053.datum294.root Elkies28.K28Q053.datum295.root
    38910 38911 38912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum293 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum293 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum294 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum294 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum294 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum295 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum295 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum295 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140148) =
      [(38910, 2), (38911, 2), (38912, 2)])

/-- Fully split scalar CSR row 140149, above 467239. -/
theorem row_140149 : ordinaryPi (FullData.A.row (140149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467239) := ⟨Elkies28.K28Q053.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140149 : Fin 149155) 467239
    Elkies28.K28Q053.datum303.translatedRoot Elkies28.K28Q053.datum304.translatedRoot Elkies28.K28Q053.datum305.translatedRoot
    Elkies28.K28Q053.datum303.exponent Elkies28.K28Q053.datum304.exponent Elkies28.K28Q053.datum305.exponent
    Elkies28.K28Q053.datum303.root Elkies28.K28Q053.datum304.root Elkies28.K28Q053.datum305.root
    38920 38921 38922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum303 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum303 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum303 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum304 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum304 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum305 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum305 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140149) =
      [(38920, 2), (38921, 2), (38922, 2)])

/-- Fully split scalar CSR row 140150, above 467293. -/
theorem row_140150 : ordinaryPi (FullData.A.row (140150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467293) := ⟨Elkies28.K28Q053.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140150 : Fin 149155) 467293
    Elkies28.K28Q053.datum307.translatedRoot Elkies28.K28Q053.datum308.translatedRoot Elkies28.K28Q053.datum309.translatedRoot
    Elkies28.K28Q053.datum307.exponent Elkies28.K28Q053.datum308.exponent Elkies28.K28Q053.datum309.exponent
    Elkies28.K28Q053.datum307.root Elkies28.K28Q053.datum308.root Elkies28.K28Q053.datum309.root
    38924 38925 38926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum307 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum307 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum308 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum308 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum309 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum309 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140150) =
      [(38924, 2), (38925, 2), (38926, 2)])

/-- Fully split scalar CSR row 140151, above 467329. -/
theorem row_140151 : ordinaryPi (FullData.A.row (140151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467329) := ⟨Elkies28.K28Q053.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140151 : Fin 149155) 467329
    Elkies28.K28Q053.datum312.translatedRoot Elkies28.K28Q053.datum313.translatedRoot Elkies28.K28Q053.datum314.translatedRoot
    Elkies28.K28Q053.datum312.exponent Elkies28.K28Q053.datum313.exponent Elkies28.K28Q053.datum314.exponent
    Elkies28.K28Q053.datum312.root Elkies28.K28Q053.datum313.root Elkies28.K28Q053.datum314.root
    38929 38930 38931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum312 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum312 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum313 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum313 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum314 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum314 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum314 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140151) =
      [(38929, 2), (38930, 2), (38931, 2)])

/-- Fully split scalar CSR row 140152, above 467353. -/
theorem row_140152 : ordinaryPi (FullData.A.row (140152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467353) := ⟨Elkies28.K28Q053.datum316.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140152 : Fin 149155) 467353
    Elkies28.K28Q053.datum316.translatedRoot Elkies28.K28Q053.datum317.translatedRoot Elkies28.K28Q053.datum318.translatedRoot
    Elkies28.K28Q053.datum316.exponent Elkies28.K28Q053.datum317.exponent Elkies28.K28Q053.datum318.exponent
    Elkies28.K28Q053.datum316.root Elkies28.K28Q053.datum317.root Elkies28.K28Q053.datum318.root
    38933 38934 38935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum316 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum316 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum317 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum317 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum318 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum318 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140152) =
      [(38933, 2), (38934, 2), (38935, 2)])

/-- Fully split scalar CSR row 140153, above 467503. -/
theorem row_140153 : ordinaryPi (FullData.A.row (140153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467503) := ⟨Elkies28.K28Q053.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140153 : Fin 149155) 467503
    Elkies28.K28Q053.datum328.translatedRoot Elkies28.K28Q053.datum329.translatedRoot Elkies28.K28Q053.datum330.translatedRoot
    Elkies28.K28Q053.datum328.exponent Elkies28.K28Q053.datum329.exponent Elkies28.K28Q053.datum330.exponent
    Elkies28.K28Q053.datum328.root Elkies28.K28Q053.datum329.root Elkies28.K28Q053.datum330.root
    38945 38946 38947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum328 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum328 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum328 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum329 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum329 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum329 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum330 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum330 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140153) =
      [(38945, 2), (38946, 2), (38947, 2)])

/-- Fully split scalar CSR row 140154, above 467527. -/
theorem row_140154 : ordinaryPi (FullData.A.row (140154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467527) := ⟨Elkies28.K28Q053.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140154 : Fin 149155) 467527
    Elkies28.K28Q053.datum331.translatedRoot Elkies28.K28Q053.datum332.translatedRoot Elkies28.K28Q053.datum333.translatedRoot
    Elkies28.K28Q053.datum331.exponent Elkies28.K28Q053.datum332.exponent Elkies28.K28Q053.datum333.exponent
    Elkies28.K28Q053.datum331.root Elkies28.K28Q053.datum332.root Elkies28.K28Q053.datum333.root
    38948 38949 38950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum331 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum331 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum332 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum332 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum333 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum333 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum333 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140154) =
      [(38948, 2), (38949, 2), (38950, 2)])

/-- Fully split scalar CSR row 140155, above 467543. -/
theorem row_140155 : ordinaryPi (FullData.A.row (140155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467543) := ⟨Elkies28.K28Q053.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140155 : Fin 149155) 467543
    Elkies28.K28Q053.datum335.translatedRoot Elkies28.K28Q053.datum336.translatedRoot Elkies28.K28Q053.datum337.translatedRoot
    Elkies28.K28Q053.datum335.exponent Elkies28.K28Q053.datum336.exponent Elkies28.K28Q053.datum337.exponent
    Elkies28.K28Q053.datum335.root Elkies28.K28Q053.datum336.root Elkies28.K28Q053.datum337.root
    38952 38953 38954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum335 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum335 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum335 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum336 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum336 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum336 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum337 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum337 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum337 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140155) =
      [(38952, 2), (38953, 2), (38954, 2)])

/-- Fully split scalar CSR row 140156, above 467617. -/
theorem row_140156 : ordinaryPi (FullData.A.row (140156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467617) := ⟨Elkies28.K28Q053.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140156 : Fin 149155) 467617
    Elkies28.K28Q053.datum340.translatedRoot Elkies28.K28Q053.datum341.translatedRoot Elkies28.K28Q053.datum342.translatedRoot
    Elkies28.K28Q053.datum340.exponent Elkies28.K28Q053.datum341.exponent Elkies28.K28Q053.datum342.exponent
    Elkies28.K28Q053.datum340.root Elkies28.K28Q053.datum341.root Elkies28.K28Q053.datum342.root
    38957 38958 38959
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum340 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum340 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum341 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum341 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum342 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum342 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38959, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140156) =
      [(38957, 2), (38958, 2), (38959, 2)])

/-- Fully split scalar CSR row 140157, above 467651. -/
theorem row_140157 : ordinaryPi (FullData.A.row (140157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467651) := ⟨Elkies28.K28Q053.datum345.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140157 : Fin 149155) 467651
    Elkies28.K28Q053.datum345.translatedRoot Elkies28.K28Q053.datum346.translatedRoot Elkies28.K28Q053.datum347.translatedRoot
    Elkies28.K28Q053.datum345.exponent Elkies28.K28Q053.datum346.exponent Elkies28.K28Q053.datum347.exponent
    Elkies28.K28Q053.datum345.root Elkies28.K28Q053.datum346.root Elkies28.K28Q053.datum347.root
    38962 38963 38964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum345 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum345 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum346 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum346 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum346 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum347 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum347 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum347 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140157) =
      [(38962, 2), (38963, 2), (38964, 2)])

/-- Fully split scalar CSR row 140158, above 467671. -/
theorem row_140158 : ordinaryPi (FullData.A.row (140158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467671) := ⟨Elkies28.K28Q053.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140158 : Fin 149155) 467671
    Elkies28.K28Q053.datum349.translatedRoot Elkies28.K28Q053.datum350.translatedRoot Elkies28.K28Q053.datum351.translatedRoot
    Elkies28.K28Q053.datum349.exponent Elkies28.K28Q053.datum350.exponent Elkies28.K28Q053.datum351.exponent
    Elkies28.K28Q053.datum349.root Elkies28.K28Q053.datum350.root Elkies28.K28Q053.datum351.root
    38966 38967 38968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum349 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum349 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum350 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum350 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum350 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum351 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum351 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum351 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140158) =
      [(38966, 2), (38967, 2), (38968, 2)])

/-- Fully split scalar CSR row 140159, above 467681. -/
theorem row_140159 : ordinaryPi (FullData.A.row (140159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467681) := ⟨Elkies28.K28Q053.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140159 : Fin 149155) 467681
    Elkies28.K28Q053.datum352.translatedRoot Elkies28.K28Q053.datum353.translatedRoot Elkies28.K28Q053.datum354.translatedRoot
    Elkies28.K28Q053.datum352.exponent Elkies28.K28Q053.datum353.exponent Elkies28.K28Q053.datum354.exponent
    Elkies28.K28Q053.datum352.root Elkies28.K28Q053.datum353.root Elkies28.K28Q053.datum354.root
    38969 38970 38971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum352 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum352 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum352 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum353 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum353 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum354 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum354 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140159) =
      [(38969, 2), (38970, 2), (38971, 2)])

/-- Fully split scalar CSR row 140160, above 467699. -/
theorem row_140160 : ordinaryPi (FullData.A.row (140160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467699) := ⟨Elkies28.K28Q053.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140160 : Fin 149155) 467699
    Elkies28.K28Q053.datum355.translatedRoot Elkies28.K28Q053.datum356.translatedRoot Elkies28.K28Q053.datum357.translatedRoot
    Elkies28.K28Q053.datum355.exponent Elkies28.K28Q053.datum356.exponent Elkies28.K28Q053.datum357.exponent
    Elkies28.K28Q053.datum355.root Elkies28.K28Q053.datum356.root Elkies28.K28Q053.datum357.root
    38972 38973 38974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum355 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum355 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum356 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum356 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum356 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum357 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum357 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum357 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140160) =
      [(38972, 2), (38973, 2), (38974, 2)])

/-- Fully split scalar CSR row 140161, above 467729. -/
theorem row_140161 : ordinaryPi (FullData.A.row (140161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467729) := ⟨Elkies28.K28Q053.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140161 : Fin 149155) 467729
    Elkies28.K28Q053.datum359.translatedRoot Elkies28.K28Q053.datum360.translatedRoot Elkies28.K28Q053.datum361.translatedRoot
    Elkies28.K28Q053.datum359.exponent Elkies28.K28Q053.datum360.exponent Elkies28.K28Q053.datum361.exponent
    Elkies28.K28Q053.datum359.root Elkies28.K28Q053.datum360.root Elkies28.K28Q053.datum361.root
    38976 38977 38978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum359 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum359 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum359 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum360 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum360 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum360 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum361 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum361 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140161) =
      [(38976, 2), (38977, 2), (38978, 2)])

/-- Fully split scalar CSR row 140162, above 467743. -/
theorem row_140162 : ordinaryPi (FullData.A.row (140162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467743) := ⟨Elkies28.K28Q053.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140162 : Fin 149155) 467743
    Elkies28.K28Q053.datum363.translatedRoot Elkies28.K28Q053.datum364.translatedRoot Elkies28.K28Q053.datum365.translatedRoot
    Elkies28.K28Q053.datum363.exponent Elkies28.K28Q053.datum364.exponent Elkies28.K28Q053.datum365.exponent
    Elkies28.K28Q053.datum363.root Elkies28.K28Q053.datum364.root Elkies28.K28Q053.datum365.root
    38980 38981 38982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum363 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum363 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum364 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum364 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum365 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum365 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140162) =
      [(38980, 2), (38981, 2), (38982, 2)])

/-- Fully split scalar CSR row 140163, above 467773. -/
theorem row_140163 : ordinaryPi (FullData.A.row (140163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467773) := ⟨Elkies28.K28Q053.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140163 : Fin 149155) 467773
    Elkies28.K28Q053.datum367.translatedRoot Elkies28.K28Q053.datum368.translatedRoot Elkies28.K28Q053.datum369.translatedRoot
    Elkies28.K28Q053.datum367.exponent Elkies28.K28Q053.datum368.exponent Elkies28.K28Q053.datum369.exponent
    Elkies28.K28Q053.datum367.root Elkies28.K28Q053.datum368.root Elkies28.K28Q053.datum369.root
    38984 38985 38986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum367 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum367 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum367 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum368 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum368 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum369 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum369 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140163) =
      [(38984, 2), (38985, 2), (38986, 2)])

/-- Fully split scalar CSR row 140164, above 467813. -/
theorem row_140164 : ordinaryPi (FullData.A.row (140164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467813) := ⟨Elkies28.K28Q053.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140164 : Fin 149155) 467813
    Elkies28.K28Q053.datum371.translatedRoot Elkies28.K28Q053.datum372.translatedRoot Elkies28.K28Q053.datum373.translatedRoot
    Elkies28.K28Q053.datum371.exponent Elkies28.K28Q053.datum372.exponent Elkies28.K28Q053.datum373.exponent
    Elkies28.K28Q053.datum371.root Elkies28.K28Q053.datum372.root Elkies28.K28Q053.datum373.root
    38988 38989 38990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum371 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum371 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum372 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum372 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum372 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum373 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum373 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum373 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140164) =
      [(38988, 2), (38989, 2), (38990, 2)])

/-- Fully split scalar CSR row 140165, above 467893. -/
theorem row_140165 : ordinaryPi (FullData.A.row (140165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 467893) := ⟨Elkies28.K28Q053.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140165 : Fin 149155) 467893
    Elkies28.K28Q053.datum380.translatedRoot Elkies28.K28Q053.datum381.translatedRoot Elkies28.K28Q053.datum382.translatedRoot
    Elkies28.K28Q053.datum380.exponent Elkies28.K28Q053.datum381.exponent Elkies28.K28Q053.datum382.exponent
    Elkies28.K28Q053.datum380.root Elkies28.K28Q053.datum381.root Elkies28.K28Q053.datum382.root
    38997 38998 38999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum380 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum380 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum380 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum381 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum381 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum381 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum382 ∈ Elkies28.K28C194.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum382 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum382 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140165) =
      [(38997, 2), (38998, 2), (38999, 2)])

/-- Fully split scalar CSR row 140166, above 468059. -/
theorem row_140166 : ordinaryPi (FullData.A.row (140166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468059) := ⟨Elkies28.K28Q053.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140166 : Fin 149155) 468059
    Elkies28.K28Q053.datum390.translatedRoot Elkies28.K28Q053.datum391.translatedRoot Elkies28.K28Q053.datum392.translatedRoot
    Elkies28.K28Q053.datum390.exponent Elkies28.K28Q053.datum391.exponent Elkies28.K28Q053.datum392.exponent
    Elkies28.K28Q053.datum390.root Elkies28.K28Q053.datum391.root Elkies28.K28Q053.datum392.root
    39007 39008 39009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum390 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum390 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum391 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum391 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum392 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum392 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum392 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140166) =
      [(39007, 2), (39008, 2), (39009, 2)])

/-- Fully split scalar CSR row 140167, above 468121. -/
theorem row_140167 : ordinaryPi (FullData.A.row (140167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468121) := ⟨Elkies28.K28Q053.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140167 : Fin 149155) 468121
    Elkies28.K28Q053.datum397.translatedRoot Elkies28.K28Q053.datum398.translatedRoot Elkies28.K28Q053.datum399.translatedRoot
    Elkies28.K28Q053.datum397.exponent Elkies28.K28Q053.datum398.exponent Elkies28.K28Q053.datum399.exponent
    Elkies28.K28Q053.datum397.root Elkies28.K28Q053.datum398.root Elkies28.K28Q053.datum399.root
    39014 39015 39016
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum397 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum397 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum397 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum398 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum398 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum398 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum399 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum399 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum399 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39016, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140167) =
      [(39014, 2), (39015, 2), (39016, 2)])

/-- Fully split scalar CSR row 140168, above 468133. -/
theorem row_140168 : ordinaryPi (FullData.A.row (140168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468133) := ⟨Elkies28.K28Q054.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140168 : Fin 149155) 468133
    Elkies28.K28Q054.datum000.translatedRoot Elkies28.K28Q054.datum001.translatedRoot Elkies28.K28Q054.datum002.translatedRoot
    Elkies28.K28Q054.datum000.exponent Elkies28.K28Q054.datum001.exponent Elkies28.K28Q054.datum002.exponent
    Elkies28.K28Q054.datum000.root Elkies28.K28Q054.datum001.root Elkies28.K28Q054.datum002.root
    39017 39018 39019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum000 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum000 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum000 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum001 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum001 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum001 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum002 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum002 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140168) =
      [(39017, 2), (39018, 2), (39019, 2)])

/-- Fully split scalar CSR row 140169, above 468271. -/
theorem row_140169 : ordinaryPi (FullData.A.row (140169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468271) := ⟨Elkies28.K28Q054.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140169 : Fin 149155) 468271
    Elkies28.K28Q054.datum007.translatedRoot Elkies28.K28Q054.datum008.translatedRoot Elkies28.K28Q054.datum009.translatedRoot
    Elkies28.K28Q054.datum007.exponent Elkies28.K28Q054.datum008.exponent Elkies28.K28Q054.datum009.exponent
    Elkies28.K28Q054.datum007.root Elkies28.K28Q054.datum008.root Elkies28.K28Q054.datum009.root
    39024 39025 39026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum007 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum007 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum008 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum008 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum008 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum009 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum009 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140169) =
      [(39024, 2), (39025, 2), (39026, 2)])

/-- Fully split scalar CSR row 140170, above 468389. -/
theorem row_140170 : ordinaryPi (FullData.A.row (140170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468389) := ⟨Elkies28.K28Q054.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140170 : Fin 149155) 468389
    Elkies28.K28Q054.datum016.translatedRoot Elkies28.K28Q054.datum017.translatedRoot Elkies28.K28Q054.datum018.translatedRoot
    Elkies28.K28Q054.datum016.exponent Elkies28.K28Q054.datum017.exponent Elkies28.K28Q054.datum018.exponent
    Elkies28.K28Q054.datum016.root Elkies28.K28Q054.datum017.root Elkies28.K28Q054.datum018.root
    39033 39034 39035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum016 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum016 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum016 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum017 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum017 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum017 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum018 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum018 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140170) =
      [(39033, 2), (39034, 2), (39035, 2)])

/-- Fully split scalar CSR row 140171, above 468463. -/
theorem row_140171 : ordinaryPi (FullData.A.row (140171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468463) := ⟨Elkies28.K28Q054.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140171 : Fin 149155) 468463
    Elkies28.K28Q054.datum020.translatedRoot Elkies28.K28Q054.datum021.translatedRoot Elkies28.K28Q054.datum022.translatedRoot
    Elkies28.K28Q054.datum020.exponent Elkies28.K28Q054.datum021.exponent Elkies28.K28Q054.datum022.exponent
    Elkies28.K28Q054.datum020.root Elkies28.K28Q054.datum021.root Elkies28.K28Q054.datum022.root
    39037 39038 39039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum020 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum020 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum021 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum021 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum021 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum022 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum022 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum022 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140171) =
      [(39037, 2), (39038, 2), (39039, 2)])

/-- Fully split scalar CSR row 140172, above 468619. -/
theorem row_140172 : ordinaryPi (FullData.A.row (140172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468619) := ⟨Elkies28.K28Q054.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140172 : Fin 149155) 468619
    Elkies28.K28Q054.datum029.translatedRoot Elkies28.K28Q054.datum030.translatedRoot Elkies28.K28Q054.datum031.translatedRoot
    Elkies28.K28Q054.datum029.exponent Elkies28.K28Q054.datum030.exponent Elkies28.K28Q054.datum031.exponent
    Elkies28.K28Q054.datum029.root Elkies28.K28Q054.datum030.root Elkies28.K28Q054.datum031.root
    39046 39047 39048
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum029 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum029 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum029 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum030 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum030 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum030 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum031 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum031 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum031 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39048, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140172) =
      [(39046, 2), (39047, 2), (39048, 2)])

/-- Fully split scalar CSR row 140173, above 468661. -/
theorem row_140173 : ordinaryPi (FullData.A.row (140173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468661) := ⟨Elkies28.K28Q054.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140173 : Fin 149155) 468661
    Elkies28.K28Q054.datum034.translatedRoot Elkies28.K28Q054.datum035.translatedRoot Elkies28.K28Q054.datum036.translatedRoot
    Elkies28.K28Q054.datum034.exponent Elkies28.K28Q054.datum035.exponent Elkies28.K28Q054.datum036.exponent
    Elkies28.K28Q054.datum034.root Elkies28.K28Q054.datum035.root Elkies28.K28Q054.datum036.root
    39051 39052 39053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum034 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum034 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum034 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum035 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum035 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum035 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum036 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum036 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum036 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140173) =
      [(39051, 2), (39052, 2), (39053, 2)])

/-- Fully split scalar CSR row 140174, above 468703. -/
theorem row_140174 : ordinaryPi (FullData.A.row (140174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468703) := ⟨Elkies28.K28Q054.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140174 : Fin 149155) 468703
    Elkies28.K28Q054.datum040.translatedRoot Elkies28.K28Q054.datum041.translatedRoot Elkies28.K28Q054.datum042.translatedRoot
    Elkies28.K28Q054.datum040.exponent Elkies28.K28Q054.datum041.exponent Elkies28.K28Q054.datum042.exponent
    Elkies28.K28Q054.datum040.root Elkies28.K28Q054.datum041.root Elkies28.K28Q054.datum042.root
    39057 39058 39059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum040 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum040 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum041 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum041 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum042 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum042 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140174) =
      [(39057, 2), (39058, 2), (39059, 2)])

/-- Fully split scalar CSR row 140175, above 468773. -/
theorem row_140175 : ordinaryPi (FullData.A.row (140175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468773) := ⟨Elkies28.K28Q054.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140175 : Fin 149155) 468773
    Elkies28.K28Q054.datum045.translatedRoot Elkies28.K28Q054.datum046.translatedRoot Elkies28.K28Q054.datum047.translatedRoot
    Elkies28.K28Q054.datum045.exponent Elkies28.K28Q054.datum046.exponent Elkies28.K28Q054.datum047.exponent
    Elkies28.K28Q054.datum045.root Elkies28.K28Q054.datum046.root Elkies28.K28Q054.datum047.root
    39062 39063 39064
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum045 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum045 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum045 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum046 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum046 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum047 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum047 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39064, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140175) =
      [(39062, 2), (39063, 2), (39064, 2)])

/-- Fully split scalar CSR row 140176, above 468899. -/
theorem row_140176 : ordinaryPi (FullData.A.row (140176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468899) := ⟨Elkies28.K28Q054.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140176 : Fin 149155) 468899
    Elkies28.K28Q054.datum056.translatedRoot Elkies28.K28Q054.datum057.translatedRoot Elkies28.K28Q054.datum058.translatedRoot
    Elkies28.K28Q054.datum056.exponent Elkies28.K28Q054.datum057.exponent Elkies28.K28Q054.datum058.exponent
    Elkies28.K28Q054.datum056.root Elkies28.K28Q054.datum057.root Elkies28.K28Q054.datum058.root
    39073 39074 39075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum056 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum056 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum057 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum057 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum058 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum058 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140176) =
      [(39073, 2), (39074, 2), (39075, 2)])

/-- Fully split scalar CSR row 140177, above 468913. -/
theorem row_140177 : ordinaryPi (FullData.A.row (140177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468913) := ⟨Elkies28.K28Q054.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140177 : Fin 149155) 468913
    Elkies28.K28Q054.datum059.translatedRoot Elkies28.K28Q054.datum060.translatedRoot Elkies28.K28Q054.datum061.translatedRoot
    Elkies28.K28Q054.datum059.exponent Elkies28.K28Q054.datum060.exponent Elkies28.K28Q054.datum061.exponent
    Elkies28.K28Q054.datum059.root Elkies28.K28Q054.datum060.root Elkies28.K28Q054.datum061.root
    39076 39077 39078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum059 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum059 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum059 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum060 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum060 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum060 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum061 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum061 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum061 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140177) =
      [(39076, 2), (39077, 2), (39078, 2)])

/-- Fully split scalar CSR row 140178, above 468953. -/
theorem row_140178 : ordinaryPi (FullData.A.row (140178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468953) := ⟨Elkies28.K28Q054.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140178 : Fin 149155) 468953
    Elkies28.K28Q054.datum062.translatedRoot Elkies28.K28Q054.datum063.translatedRoot Elkies28.K28Q054.datum064.translatedRoot
    Elkies28.K28Q054.datum062.exponent Elkies28.K28Q054.datum063.exponent Elkies28.K28Q054.datum064.exponent
    Elkies28.K28Q054.datum062.root Elkies28.K28Q054.datum063.root Elkies28.K28Q054.datum064.root
    39079 39080 39081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum062 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum062 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum062 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum063 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum063 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum063 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum064 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum064 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140178) =
      [(39079, 2), (39080, 2), (39081, 2)])

/-- Fully split scalar CSR row 140179, above 468983. -/
theorem row_140179 : ordinaryPi (FullData.A.row (140179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 468983) := ⟨Elkies28.K28Q054.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140179 : Fin 149155) 468983
    Elkies28.K28Q054.datum065.translatedRoot Elkies28.K28Q054.datum066.translatedRoot Elkies28.K28Q054.datum067.translatedRoot
    Elkies28.K28Q054.datum065.exponent Elkies28.K28Q054.datum066.exponent Elkies28.K28Q054.datum067.exponent
    Elkies28.K28Q054.datum065.root Elkies28.K28Q054.datum066.root Elkies28.K28Q054.datum067.root
    39082 39083 39084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum065 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum065 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum066 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum066 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum067 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum067 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140179) =
      [(39082, 2), (39083, 2), (39084, 2)])

/-- Fully split scalar CSR row 140180, above 469009. -/
theorem row_140180 : ordinaryPi (FullData.A.row (140180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 469009) := ⟨Elkies28.K28Q054.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140180 : Fin 149155) 469009
    Elkies28.K28Q054.datum068.translatedRoot Elkies28.K28Q054.datum069.translatedRoot Elkies28.K28Q054.datum070.translatedRoot
    Elkies28.K28Q054.datum068.exponent Elkies28.K28Q054.datum069.exponent Elkies28.K28Q054.datum070.exponent
    Elkies28.K28Q054.datum068.root Elkies28.K28Q054.datum069.root Elkies28.K28Q054.datum070.root
    39085 39086 39087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum068 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum068 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum069 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum069 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum070 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum070 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum070 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140180) =
      [(39085, 2), (39086, 2), (39087, 2)])

/-- Fully split scalar CSR row 140181, above 469127. -/
theorem row_140181 : ordinaryPi (FullData.A.row (140181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 469127) := ⟨Elkies28.K28Q054.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140181 : Fin 149155) 469127
    Elkies28.K28Q054.datum076.translatedRoot Elkies28.K28Q054.datum077.translatedRoot Elkies28.K28Q054.datum078.translatedRoot
    Elkies28.K28Q054.datum076.exponent Elkies28.K28Q054.datum077.exponent Elkies28.K28Q054.datum078.exponent
    Elkies28.K28Q054.datum076.root Elkies28.K28Q054.datum077.root Elkies28.K28Q054.datum078.root
    39093 39094 39095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum076 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum076 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum077 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum077 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum078 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum078 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140181) =
      [(39093, 2), (39094, 2), (39095, 2)])

/-- Fully split scalar CSR row 140182, above 469229. -/
theorem row_140182 : ordinaryPi (FullData.A.row (140182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 469229) := ⟨Elkies28.K28Q054.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140182 : Fin 149155) 469229
    Elkies28.K28Q054.datum084.translatedRoot Elkies28.K28Q054.datum085.translatedRoot Elkies28.K28Q054.datum086.translatedRoot
    Elkies28.K28Q054.datum084.exponent Elkies28.K28Q054.datum085.exponent Elkies28.K28Q054.datum086.exponent
    Elkies28.K28Q054.datum084.root Elkies28.K28Q054.datum085.root Elkies28.K28Q054.datum086.root
    39101 39102 39103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum084 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum084 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum085 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum085 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum086 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum086 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140182) =
      [(39101, 2), (39102, 2), (39103, 2)])

/-- Fully split scalar CSR row 140183, above 469303. -/
theorem row_140183 : ordinaryPi (FullData.A.row (140183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 469303) := ⟨Elkies28.K28Q054.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140183 : Fin 149155) 469303
    Elkies28.K28Q054.datum091.translatedRoot Elkies28.K28Q054.datum092.translatedRoot Elkies28.K28Q054.datum093.translatedRoot
    Elkies28.K28Q054.datum091.exponent Elkies28.K28Q054.datum092.exponent Elkies28.K28Q054.datum093.exponent
    Elkies28.K28Q054.datum091.root Elkies28.K28Q054.datum092.root Elkies28.K28Q054.datum093.root
    39108 39109 39110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum091 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum091 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum092 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum092 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum093 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum093 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140183) =
      [(39108, 2), (39109, 2), (39110, 2)])

/-- Fully split scalar CSR row 140184, above 469369. -/
theorem row_140184 : ordinaryPi (FullData.A.row (140184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 469369) := ⟨Elkies28.K28Q054.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140184 : Fin 149155) 469369
    Elkies28.K28Q054.datum098.translatedRoot Elkies28.K28Q054.datum099.translatedRoot Elkies28.K28Q054.datum100.translatedRoot
    Elkies28.K28Q054.datum098.exponent Elkies28.K28Q054.datum099.exponent Elkies28.K28Q054.datum100.exponent
    Elkies28.K28Q054.datum098.root Elkies28.K28Q054.datum099.root Elkies28.K28Q054.datum100.root
    39115 39116 39117
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum098 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum098 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum099 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum099 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum100 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum100 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39117, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140184) =
      [(39115, 2), (39116, 2), (39117, 2)])

/-- Fully split scalar CSR row 140185, above 469541. -/
theorem row_140185 : ordinaryPi (FullData.A.row (140185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 469541) := ⟨Elkies28.K28Q054.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140185 : Fin 149155) 469541
    Elkies28.K28Q054.datum105.translatedRoot Elkies28.K28Q054.datum106.translatedRoot Elkies28.K28Q054.datum107.translatedRoot
    Elkies28.K28Q054.datum105.exponent Elkies28.K28Q054.datum106.exponent Elkies28.K28Q054.datum107.exponent
    Elkies28.K28Q054.datum105.root Elkies28.K28Q054.datum106.root Elkies28.K28Q054.datum107.root
    39122 39123 39124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum105 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum105 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum106 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum106 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum107 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum107 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140185) =
      [(39122, 2), (39123, 2), (39124, 2)])

/-- Fully split scalar CSR row 140186, above 469673. -/
theorem row_140186 : ordinaryPi (FullData.A.row (140186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 469673) := ⟨Elkies28.K28Q054.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140186 : Fin 149155) 469673
    Elkies28.K28Q054.datum112.translatedRoot Elkies28.K28Q054.datum113.translatedRoot Elkies28.K28Q054.datum114.translatedRoot
    Elkies28.K28Q054.datum112.exponent Elkies28.K28Q054.datum113.exponent Elkies28.K28Q054.datum114.exponent
    Elkies28.K28Q054.datum112.root Elkies28.K28Q054.datum113.root Elkies28.K28Q054.datum114.root
    39129 39130 39131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum112 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum112 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum113 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum113 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum113 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum114 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum114 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum114 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140186) =
      [(39129, 2), (39130, 2), (39131, 2)])

/-- Fully split scalar CSR row 140187, above 469717. -/
theorem row_140187 : ordinaryPi (FullData.A.row (140187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 469717) := ⟨Elkies28.K28Q054.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140187 : Fin 149155) 469717
    Elkies28.K28Q054.datum115.translatedRoot Elkies28.K28Q054.datum116.translatedRoot Elkies28.K28Q054.datum117.translatedRoot
    Elkies28.K28Q054.datum115.exponent Elkies28.K28Q054.datum116.exponent Elkies28.K28Q054.datum117.exponent
    Elkies28.K28Q054.datum115.root Elkies28.K28Q054.datum116.root Elkies28.K28Q054.datum117.root
    39132 39133 39134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum115 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum115 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum116 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum116 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum117 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum117 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140187) =
      [(39132, 2), (39133, 2), (39134, 2)])

/-- Fully split scalar CSR row 140188, above 469849. -/
theorem row_140188 : ordinaryPi (FullData.A.row (140188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 469849) := ⟨Elkies28.K28Q054.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140188 : Fin 149155) 469849
    Elkies28.K28Q054.datum125.translatedRoot Elkies28.K28Q054.datum126.translatedRoot Elkies28.K28Q054.datum127.translatedRoot
    Elkies28.K28Q054.datum125.exponent Elkies28.K28Q054.datum126.exponent Elkies28.K28Q054.datum127.exponent
    Elkies28.K28Q054.datum125.root Elkies28.K28Q054.datum126.root Elkies28.K28Q054.datum127.root
    39142 39143 39144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum125 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum125 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum126 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum126 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum126 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum127 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum127 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140188) =
      [(39142, 2), (39143, 2), (39144, 2)])

/-- Fully split scalar CSR row 140189, above 469877. -/
theorem row_140189 : ordinaryPi (FullData.A.row (140189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 469877) := ⟨Elkies28.K28Q054.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140189 : Fin 149155) 469877
    Elkies28.K28Q054.datum128.translatedRoot Elkies28.K28Q054.datum129.translatedRoot Elkies28.K28Q054.datum130.translatedRoot
    Elkies28.K28Q054.datum128.exponent Elkies28.K28Q054.datum129.exponent Elkies28.K28Q054.datum130.exponent
    Elkies28.K28Q054.datum128.root Elkies28.K28Q054.datum129.root Elkies28.K28Q054.datum130.root
    39145 39146 39147
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum128 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum128 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum129 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum129 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum130 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum130 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39147, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140189) =
      [(39145, 2), (39146, 2), (39147, 2)])

/-- Fully split scalar CSR row 140190, above 469939. -/
theorem row_140190 : ordinaryPi (FullData.A.row (140190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 469939) := ⟨Elkies28.K28Q054.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140190 : Fin 149155) 469939
    Elkies28.K28Q054.datum132.translatedRoot Elkies28.K28Q054.datum133.translatedRoot Elkies28.K28Q054.datum134.translatedRoot
    Elkies28.K28Q054.datum132.exponent Elkies28.K28Q054.datum133.exponent Elkies28.K28Q054.datum134.exponent
    Elkies28.K28Q054.datum132.root Elkies28.K28Q054.datum133.root Elkies28.K28Q054.datum134.root
    39149 39150 39151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum132 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum132 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum133 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum133 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum134 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum134 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140190) =
      [(39149, 2), (39150, 2), (39151, 2)])

/-- Fully split scalar CSR row 140191, above 470059. -/
theorem row_140191 : ordinaryPi (FullData.A.row (140191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470059) := ⟨Elkies28.K28Q054.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140191 : Fin 149155) 470059
    Elkies28.K28Q054.datum137.translatedRoot Elkies28.K28Q054.datum138.translatedRoot Elkies28.K28Q054.datum139.translatedRoot
    Elkies28.K28Q054.datum137.exponent Elkies28.K28Q054.datum138.exponent Elkies28.K28Q054.datum139.exponent
    Elkies28.K28Q054.datum137.root Elkies28.K28Q054.datum138.root Elkies28.K28Q054.datum139.root
    39154 39155 39156
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum137 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum137 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum137 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum138 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum138 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum138 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum139 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum139 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum139 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39156, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140191) =
      [(39154, 2), (39155, 2), (39156, 2)])

/-- Fully split scalar CSR row 140192, above 470081. -/
theorem row_140192 : ordinaryPi (FullData.A.row (140192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470081) := ⟨Elkies28.K28Q054.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140192 : Fin 149155) 470081
    Elkies28.K28Q054.datum140.translatedRoot Elkies28.K28Q054.datum141.translatedRoot Elkies28.K28Q054.datum142.translatedRoot
    Elkies28.K28Q054.datum140.exponent Elkies28.K28Q054.datum141.exponent Elkies28.K28Q054.datum142.exponent
    Elkies28.K28Q054.datum140.root Elkies28.K28Q054.datum141.root Elkies28.K28Q054.datum142.root
    39157 39158 39159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum140 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum140 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum140 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum141 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum141 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum142 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum142 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140192) =
      [(39157, 2), (39158, 2), (39159, 2)])

/-- Fully split scalar CSR row 140193, above 470087. -/
theorem row_140193 : ordinaryPi (FullData.A.row (140193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470087) := ⟨Elkies28.K28Q054.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140193 : Fin 149155) 470087
    Elkies28.K28Q054.datum144.translatedRoot Elkies28.K28Q054.datum145.translatedRoot Elkies28.K28Q054.datum146.translatedRoot
    Elkies28.K28Q054.datum144.exponent Elkies28.K28Q054.datum145.exponent Elkies28.K28Q054.datum146.exponent
    Elkies28.K28Q054.datum144.root Elkies28.K28Q054.datum145.root Elkies28.K28Q054.datum146.root
    39161 39162 39163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum144 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum144 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum144 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum145 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum145 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum145 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum146 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum146 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum146 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140193) =
      [(39161, 2), (39162, 2), (39163, 2)])

/-- Fully split scalar CSR row 140194, above 470167. -/
theorem row_140194 : ordinaryPi (FullData.A.row (140194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470167) := ⟨Elkies28.K28Q054.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140194 : Fin 149155) 470167
    Elkies28.K28Q054.datum148.translatedRoot Elkies28.K28Q054.datum149.translatedRoot Elkies28.K28Q054.datum150.translatedRoot
    Elkies28.K28Q054.datum148.exponent Elkies28.K28Q054.datum149.exponent Elkies28.K28Q054.datum150.exponent
    Elkies28.K28Q054.datum148.root Elkies28.K28Q054.datum149.root Elkies28.K28Q054.datum150.root
    39165 39166 39167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum148 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum148 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum149 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum149 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum150 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum150 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140194) =
      [(39165, 2), (39166, 2), (39167, 2)])

/-- Fully split scalar CSR row 140195, above 470179. -/
theorem row_140195 : ordinaryPi (FullData.A.row (140195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470179) := ⟨Elkies28.K28Q054.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140195 : Fin 149155) 470179
    Elkies28.K28Q054.datum151.translatedRoot Elkies28.K28Q054.datum152.translatedRoot Elkies28.K28Q054.datum153.translatedRoot
    Elkies28.K28Q054.datum151.exponent Elkies28.K28Q054.datum152.exponent Elkies28.K28Q054.datum153.exponent
    Elkies28.K28Q054.datum151.root Elkies28.K28Q054.datum152.root Elkies28.K28Q054.datum153.root
    39168 39169 39170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum151 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum151 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum151 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum152 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum152 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum152 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum153 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum153 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum153 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140195) =
      [(39168, 2), (39169, 2), (39170, 2)])

/-- Fully split scalar CSR row 140196, above 470201. -/
theorem row_140196 : ordinaryPi (FullData.A.row (140196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470201) := ⟨Elkies28.K28Q054.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140196 : Fin 149155) 470201
    Elkies28.K28Q054.datum154.translatedRoot Elkies28.K28Q054.datum155.translatedRoot Elkies28.K28Q054.datum156.translatedRoot
    Elkies28.K28Q054.datum154.exponent Elkies28.K28Q054.datum155.exponent Elkies28.K28Q054.datum156.exponent
    Elkies28.K28Q054.datum154.root Elkies28.K28Q054.datum155.root Elkies28.K28Q054.datum156.root
    39171 39172 39173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum154 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum154 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum154 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum155 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum155 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum156 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum156 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140196) =
      [(39171, 2), (39172, 2), (39173, 2)])

/-- Fully split scalar CSR row 140197, above 470213. -/
theorem row_140197 : ordinaryPi (FullData.A.row (140197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470213) := ⟨Elkies28.K28Q054.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140197 : Fin 149155) 470213
    Elkies28.K28Q054.datum158.translatedRoot Elkies28.K28Q054.datum159.translatedRoot Elkies28.K28Q054.datum160.translatedRoot
    Elkies28.K28Q054.datum158.exponent Elkies28.K28Q054.datum159.exponent Elkies28.K28Q054.datum160.exponent
    Elkies28.K28Q054.datum158.root Elkies28.K28Q054.datum159.root Elkies28.K28Q054.datum160.root
    39175 39176 39177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum158 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum158 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum158 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum159 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum159 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum160 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum160 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140197) =
      [(39175, 2), (39176, 2), (39177, 2)])

/-- Fully split scalar CSR row 140198, above 470227. -/
theorem row_140198 : ordinaryPi (FullData.A.row (140198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470227) := ⟨Elkies28.K28Q054.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140198 : Fin 149155) 470227
    Elkies28.K28Q054.datum161.translatedRoot Elkies28.K28Q054.datum162.translatedRoot Elkies28.K28Q054.datum163.translatedRoot
    Elkies28.K28Q054.datum161.exponent Elkies28.K28Q054.datum162.exponent Elkies28.K28Q054.datum163.exponent
    Elkies28.K28Q054.datum161.root Elkies28.K28Q054.datum162.root Elkies28.K28Q054.datum163.root
    39178 39179 39180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum161 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum161 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum162 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum162 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum163 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum163 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140198) =
      [(39178, 2), (39179, 2), (39180, 2)])

/-- Fully split scalar CSR row 140199, above 470263. -/
theorem row_140199 : ordinaryPi (FullData.A.row (140199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470263) := ⟨Elkies28.K28Q054.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140199 : Fin 149155) 470263
    Elkies28.K28Q054.datum165.translatedRoot Elkies28.K28Q054.datum166.translatedRoot Elkies28.K28Q054.datum167.translatedRoot
    Elkies28.K28Q054.datum165.exponent Elkies28.K28Q054.datum166.exponent Elkies28.K28Q054.datum167.exponent
    Elkies28.K28Q054.datum165.root Elkies28.K28Q054.datum166.root Elkies28.K28Q054.datum167.root
    39182 39183 39184
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum165 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum165 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum166 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum166 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum166 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum167 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum167 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum167 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39184, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140199) =
      [(39182, 2), (39183, 2), (39184, 2)])

/-- Fully split scalar CSR row 140200, above 470279. -/
theorem row_140200 : ordinaryPi (FullData.A.row (140200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470279) := ⟨Elkies28.K28Q054.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140200 : Fin 149155) 470279
    Elkies28.K28Q054.datum168.translatedRoot Elkies28.K28Q054.datum169.translatedRoot Elkies28.K28Q054.datum170.translatedRoot
    Elkies28.K28Q054.datum168.exponent Elkies28.K28Q054.datum169.exponent Elkies28.K28Q054.datum170.exponent
    Elkies28.K28Q054.datum168.root Elkies28.K28Q054.datum169.root Elkies28.K28Q054.datum170.root
    39185 39186 39187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum168 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum168 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum169 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum169 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum170 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum170 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140200) =
      [(39185, 2), (39186, 2), (39187, 2)])

/-- Fully split scalar CSR row 140201, above 470297. -/
theorem row_140201 : ordinaryPi (FullData.A.row (140201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470297) := ⟨Elkies28.K28Q054.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140201 : Fin 149155) 470297
    Elkies28.K28Q054.datum171.translatedRoot Elkies28.K28Q054.datum172.translatedRoot Elkies28.K28Q054.datum173.translatedRoot
    Elkies28.K28Q054.datum171.exponent Elkies28.K28Q054.datum172.exponent Elkies28.K28Q054.datum173.exponent
    Elkies28.K28Q054.datum171.root Elkies28.K28Q054.datum172.root Elkies28.K28Q054.datum173.root
    39188 39189 39190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum171 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum171 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum171 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum172 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum172 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum172 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum173 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum173 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum173 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140201) =
      [(39188, 2), (39189, 2), (39190, 2)])

/-- Fully split scalar CSR row 140202, above 470389. -/
theorem row_140202 : ordinaryPi (FullData.A.row (140202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470389) := ⟨Elkies28.K28Q054.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140202 : Fin 149155) 470389
    Elkies28.K28Q054.datum178.translatedRoot Elkies28.K28Q054.datum179.translatedRoot Elkies28.K28Q054.datum180.translatedRoot
    Elkies28.K28Q054.datum178.exponent Elkies28.K28Q054.datum179.exponent Elkies28.K28Q054.datum180.exponent
    Elkies28.K28Q054.datum178.root Elkies28.K28Q054.datum179.root Elkies28.K28Q054.datum180.root
    39195 39196 39197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum178 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum178 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum179 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum179 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum180 ∈ Elkies28.K28C195.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum180 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140202) =
      [(39195, 2), (39196, 2), (39197, 2)])

/-- Fully split scalar CSR row 140203, above 470521. -/
theorem row_140203 : ordinaryPi (FullData.A.row (140203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470521) := ⟨Elkies28.K28Q054.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140203 : Fin 149155) 470521
    Elkies28.K28Q054.datum189.translatedRoot Elkies28.K28Q054.datum190.translatedRoot Elkies28.K28Q054.datum191.translatedRoot
    Elkies28.K28Q054.datum189.exponent Elkies28.K28Q054.datum190.exponent Elkies28.K28Q054.datum191.exponent
    Elkies28.K28Q054.datum189.root Elkies28.K28Q054.datum190.root Elkies28.K28Q054.datum191.root
    39206 39207 39208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum189 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum189 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum190 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum190 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum191 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum191 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140203) =
      [(39206, 2), (39207, 2), (39208, 2)])

/-- Fully split scalar CSR row 140204, above 470539. -/
theorem row_140204 : ordinaryPi (FullData.A.row (140204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470539) := ⟨Elkies28.K28Q054.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140204 : Fin 149155) 470539
    Elkies28.K28Q054.datum192.translatedRoot Elkies28.K28Q054.datum193.translatedRoot Elkies28.K28Q054.datum194.translatedRoot
    Elkies28.K28Q054.datum192.exponent Elkies28.K28Q054.datum193.exponent Elkies28.K28Q054.datum194.exponent
    Elkies28.K28Q054.datum192.root Elkies28.K28Q054.datum193.root Elkies28.K28Q054.datum194.root
    39209 39210 39211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum192 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum192 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum192 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum193 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum193 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum193 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum194 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum194 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140204) =
      [(39209, 2), (39210, 2), (39211, 2)])

/-- Fully split scalar CSR row 140205, above 470663. -/
theorem row_140205 : ordinaryPi (FullData.A.row (140205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470663) := ⟨Elkies28.K28Q054.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140205 : Fin 149155) 470663
    Elkies28.K28Q054.datum202.translatedRoot Elkies28.K28Q054.datum203.translatedRoot Elkies28.K28Q054.datum204.translatedRoot
    Elkies28.K28Q054.datum202.exponent Elkies28.K28Q054.datum203.exponent Elkies28.K28Q054.datum204.exponent
    Elkies28.K28Q054.datum202.root Elkies28.K28Q054.datum203.root Elkies28.K28Q054.datum204.root
    39219 39220 39221
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum202 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum202 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum203 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum203 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum204 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum204 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39221, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140205) =
      [(39219, 2), (39220, 2), (39221, 2)])

/-- Fully split scalar CSR row 140206, above 470711. -/
theorem row_140206 : ordinaryPi (FullData.A.row (140206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470711) := ⟨Elkies28.K28Q054.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140206 : Fin 149155) 470711
    Elkies28.K28Q054.datum206.translatedRoot Elkies28.K28Q054.datum207.translatedRoot Elkies28.K28Q054.datum208.translatedRoot
    Elkies28.K28Q054.datum206.exponent Elkies28.K28Q054.datum207.exponent Elkies28.K28Q054.datum208.exponent
    Elkies28.K28Q054.datum206.root Elkies28.K28Q054.datum207.root Elkies28.K28Q054.datum208.root
    39223 39224 39225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum206 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum206 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum207 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum207 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum208 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum208 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140206) =
      [(39223, 2), (39224, 2), (39225, 2)])

/-- Fully split scalar CSR row 140207, above 470831. -/
theorem row_140207 : ordinaryPi (FullData.A.row (140207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470831) := ⟨Elkies28.K28Q054.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140207 : Fin 149155) 470831
    Elkies28.K28Q054.datum214.translatedRoot Elkies28.K28Q054.datum215.translatedRoot Elkies28.K28Q054.datum216.translatedRoot
    Elkies28.K28Q054.datum214.exponent Elkies28.K28Q054.datum215.exponent Elkies28.K28Q054.datum216.exponent
    Elkies28.K28Q054.datum214.root Elkies28.K28Q054.datum215.root Elkies28.K28Q054.datum216.root
    39231 39232 39233
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum214 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum214 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum215 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum215 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum216 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum216 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39233, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140207) =
      [(39231, 2), (39232, 2), (39233, 2)])

/-- Fully split scalar CSR row 140208, above 470881. -/
theorem row_140208 : ordinaryPi (FullData.A.row (140208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470881) := ⟨Elkies28.K28Q054.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140208 : Fin 149155) 470881
    Elkies28.K28Q054.datum219.translatedRoot Elkies28.K28Q054.datum220.translatedRoot Elkies28.K28Q054.datum221.translatedRoot
    Elkies28.K28Q054.datum219.exponent Elkies28.K28Q054.datum220.exponent Elkies28.K28Q054.datum221.exponent
    Elkies28.K28Q054.datum219.root Elkies28.K28Q054.datum220.root Elkies28.K28Q054.datum221.root
    39236 39237 39238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum219 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum219 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum220 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum220 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum220 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum221 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum221 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum221 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140208) =
      [(39236, 2), (39237, 2), (39238, 2)])

/-- Fully split scalar CSR row 140209, above 470891. -/
theorem row_140209 : ordinaryPi (FullData.A.row (140209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 470891) := ⟨Elkies28.K28Q054.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140209 : Fin 149155) 470891
    Elkies28.K28Q054.datum223.translatedRoot Elkies28.K28Q054.datum224.translatedRoot Elkies28.K28Q054.datum225.translatedRoot
    Elkies28.K28Q054.datum223.exponent Elkies28.K28Q054.datum224.exponent Elkies28.K28Q054.datum225.exponent
    Elkies28.K28Q054.datum223.root Elkies28.K28Q054.datum224.root Elkies28.K28Q054.datum225.root
    39240 39241 39242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum223 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum223 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum223 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum224 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum224 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum225 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum225 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140209) =
      [(39240, 2), (39241, 2), (39242, 2)])

/-- Fully split scalar CSR row 140210, above 471173. -/
theorem row_140210 : ordinaryPi (FullData.A.row (140210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471173) := ⟨Elkies28.K28Q054.datum238.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140210 : Fin 149155) 471173
    Elkies28.K28Q054.datum238.translatedRoot Elkies28.K28Q054.datum239.translatedRoot Elkies28.K28Q054.datum240.translatedRoot
    Elkies28.K28Q054.datum238.exponent Elkies28.K28Q054.datum239.exponent Elkies28.K28Q054.datum240.exponent
    Elkies28.K28Q054.datum238.root Elkies28.K28Q054.datum239.root Elkies28.K28Q054.datum240.root
    39255 39256 39257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum238 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum238 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum239 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum239 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum240 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum240 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum240 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140210) =
      [(39255, 2), (39256, 2), (39257, 2)])

/-- Fully split scalar CSR row 140211, above 471193. -/
theorem row_140211 : ordinaryPi (FullData.A.row (140211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471193) := ⟨Elkies28.K28Q054.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140211 : Fin 149155) 471193
    Elkies28.K28Q054.datum243.translatedRoot Elkies28.K28Q054.datum244.translatedRoot Elkies28.K28Q054.datum245.translatedRoot
    Elkies28.K28Q054.datum243.exponent Elkies28.K28Q054.datum244.exponent Elkies28.K28Q054.datum245.exponent
    Elkies28.K28Q054.datum243.root Elkies28.K28Q054.datum244.root Elkies28.K28Q054.datum245.root
    39260 39261 39262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum243 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum243 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum244 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum244 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum245 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum245 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140211) =
      [(39260, 2), (39261, 2), (39262, 2)])

/-- Fully split scalar CSR row 140212, above 471391. -/
theorem row_140212 : ordinaryPi (FullData.A.row (140212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471391) := ⟨Elkies28.K28Q054.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140212 : Fin 149155) 471391
    Elkies28.K28Q054.datum254.translatedRoot Elkies28.K28Q054.datum255.translatedRoot Elkies28.K28Q054.datum256.translatedRoot
    Elkies28.K28Q054.datum254.exponent Elkies28.K28Q054.datum255.exponent Elkies28.K28Q054.datum256.exponent
    Elkies28.K28Q054.datum254.root Elkies28.K28Q054.datum255.root Elkies28.K28Q054.datum256.root
    39271 39272 39273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum254 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum254 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum255 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum255 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum256 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum256 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140212) =
      [(39271, 2), (39272, 2), (39273, 2)])

/-- Fully split scalar CSR row 140213, above 471407. -/
theorem row_140213 : ordinaryPi (FullData.A.row (140213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471407) := ⟨Elkies28.K28Q054.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140213 : Fin 149155) 471407
    Elkies28.K28Q054.datum257.translatedRoot Elkies28.K28Q054.datum258.translatedRoot Elkies28.K28Q054.datum259.translatedRoot
    Elkies28.K28Q054.datum257.exponent Elkies28.K28Q054.datum258.exponent Elkies28.K28Q054.datum259.exponent
    Elkies28.K28Q054.datum257.root Elkies28.K28Q054.datum258.root Elkies28.K28Q054.datum259.root
    39274 39275 39276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum257 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum257 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum258 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum258 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum259 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum259 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum259 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140213) =
      [(39274, 2), (39275, 2), (39276, 2)])

/-- Fully split scalar CSR row 140214, above 471503. -/
theorem row_140214 : ordinaryPi (FullData.A.row (140214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471503) := ⟨Elkies28.K28Q054.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140214 : Fin 149155) 471503
    Elkies28.K28Q054.datum264.translatedRoot Elkies28.K28Q054.datum265.translatedRoot Elkies28.K28Q054.datum266.translatedRoot
    Elkies28.K28Q054.datum264.exponent Elkies28.K28Q054.datum265.exponent Elkies28.K28Q054.datum266.exponent
    Elkies28.K28Q054.datum264.root Elkies28.K28Q054.datum265.root Elkies28.K28Q054.datum266.root
    39281 39282 39283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum264 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum264 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum264 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum265 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum265 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum265 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum266 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum266 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140214) =
      [(39281, 2), (39282, 2), (39283, 2)])

/-- Fully split scalar CSR row 140215, above 471539. -/
theorem row_140215 : ordinaryPi (FullData.A.row (140215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471539) := ⟨Elkies28.K28Q054.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140215 : Fin 149155) 471539
    Elkies28.K28Q054.datum269.translatedRoot Elkies28.K28Q054.datum270.translatedRoot Elkies28.K28Q054.datum271.translatedRoot
    Elkies28.K28Q054.datum269.exponent Elkies28.K28Q054.datum270.exponent Elkies28.K28Q054.datum271.exponent
    Elkies28.K28Q054.datum269.root Elkies28.K28Q054.datum270.root Elkies28.K28Q054.datum271.root
    39286 39287 39288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum269 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum269 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum270 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum270 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum270 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum271 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum271 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum271 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140215) =
      [(39286, 2), (39287, 2), (39288, 2)])

/-- Fully split scalar CSR row 140216, above 471619. -/
theorem row_140216 : ordinaryPi (FullData.A.row (140216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471619) := ⟨Elkies28.K28Q054.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140216 : Fin 149155) 471619
    Elkies28.K28Q054.datum275.translatedRoot Elkies28.K28Q054.datum276.translatedRoot Elkies28.K28Q054.datum277.translatedRoot
    Elkies28.K28Q054.datum275.exponent Elkies28.K28Q054.datum276.exponent Elkies28.K28Q054.datum277.exponent
    Elkies28.K28Q054.datum275.root Elkies28.K28Q054.datum276.root Elkies28.K28Q054.datum277.root
    39292 39293 39294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum275 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum275 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum276 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum276 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum277 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum277 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum277 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140216) =
      [(39292, 2), (39293, 2), (39294, 2)])

/-- Fully split scalar CSR row 140217, above 471671. -/
theorem row_140217 : ordinaryPi (FullData.A.row (140217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471671) := ⟨Elkies28.K28Q054.datum280.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140217 : Fin 149155) 471671
    Elkies28.K28Q054.datum280.translatedRoot Elkies28.K28Q054.datum281.translatedRoot Elkies28.K28Q054.datum282.translatedRoot
    Elkies28.K28Q054.datum280.exponent Elkies28.K28Q054.datum281.exponent Elkies28.K28Q054.datum282.exponent
    Elkies28.K28Q054.datum280.root Elkies28.K28Q054.datum281.root Elkies28.K28Q054.datum282.root
    39297 39298 39299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum280 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum280 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum280 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum281 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum281 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum281 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum282 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum282 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum282 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140217) =
      [(39297, 2), (39298, 2), (39299, 2)])

/-- Fully split scalar CSR row 140218, above 471749. -/
theorem row_140218 : ordinaryPi (FullData.A.row (140218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471749) := ⟨Elkies28.K28Q054.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140218 : Fin 149155) 471749
    Elkies28.K28Q054.datum285.translatedRoot Elkies28.K28Q054.datum286.translatedRoot Elkies28.K28Q054.datum287.translatedRoot
    Elkies28.K28Q054.datum285.exponent Elkies28.K28Q054.datum286.exponent Elkies28.K28Q054.datum287.exponent
    Elkies28.K28Q054.datum285.root Elkies28.K28Q054.datum286.root Elkies28.K28Q054.datum287.root
    39302 39303 39304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum285 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum285 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum285 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum286 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum286 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum287 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum287 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140218) =
      [(39302, 2), (39303, 2), (39304, 2)])

/-- Fully split scalar CSR row 140219, above 471791. -/
theorem row_140219 : ordinaryPi (FullData.A.row (140219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471791) := ⟨Elkies28.K28Q054.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140219 : Fin 149155) 471791
    Elkies28.K28Q054.datum290.translatedRoot Elkies28.K28Q054.datum291.translatedRoot Elkies28.K28Q054.datum292.translatedRoot
    Elkies28.K28Q054.datum290.exponent Elkies28.K28Q054.datum291.exponent Elkies28.K28Q054.datum292.exponent
    Elkies28.K28Q054.datum290.root Elkies28.K28Q054.datum291.root Elkies28.K28Q054.datum292.root
    39307 39308 39309
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum290 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum290 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum290 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum291 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum291 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum292 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum292 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39309, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140219) =
      [(39307, 2), (39308, 2), (39309, 2)])

/-- Fully split scalar CSR row 140220, above 471803. -/
theorem row_140220 : ordinaryPi (FullData.A.row (140220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471803) := ⟨Elkies28.K28Q054.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140220 : Fin 149155) 471803
    Elkies28.K28Q054.datum293.translatedRoot Elkies28.K28Q054.datum294.translatedRoot Elkies28.K28Q054.datum295.translatedRoot
    Elkies28.K28Q054.datum293.exponent Elkies28.K28Q054.datum294.exponent Elkies28.K28Q054.datum295.exponent
    Elkies28.K28Q054.datum293.root Elkies28.K28Q054.datum294.root Elkies28.K28Q054.datum295.root
    39310 39311 39312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum293 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum293 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum294 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum294 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum294 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum295 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum295 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum295 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140220) =
      [(39310, 2), (39311, 2), (39312, 2)])

/-- Fully split scalar CSR row 140221, above 471817. -/
theorem row_140221 : ordinaryPi (FullData.A.row (140221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471817) := ⟨Elkies28.K28Q054.datum296.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140221 : Fin 149155) 471817
    Elkies28.K28Q054.datum296.translatedRoot Elkies28.K28Q054.datum297.translatedRoot Elkies28.K28Q054.datum298.translatedRoot
    Elkies28.K28Q054.datum296.exponent Elkies28.K28Q054.datum297.exponent Elkies28.K28Q054.datum298.exponent
    Elkies28.K28Q054.datum296.root Elkies28.K28Q054.datum297.root Elkies28.K28Q054.datum298.root
    39313 39314 39315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum296 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum296 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum296 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum297 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum297 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum297 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum298 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum298 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum298 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140221) =
      [(39313, 2), (39314, 2), (39315, 2)])

/-- Fully split scalar CSR row 140222, above 471943. -/
theorem row_140222 : ordinaryPi (FullData.A.row (140222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 471943) := ⟨Elkies28.K28Q054.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140222 : Fin 149155) 471943
    Elkies28.K28Q054.datum305.translatedRoot Elkies28.K28Q054.datum306.translatedRoot Elkies28.K28Q054.datum307.translatedRoot
    Elkies28.K28Q054.datum305.exponent Elkies28.K28Q054.datum306.exponent Elkies28.K28Q054.datum307.exponent
    Elkies28.K28Q054.datum305.root Elkies28.K28Q054.datum306.root Elkies28.K28Q054.datum307.root
    39322 39323 39324
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum305 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum305 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum306 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum306 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum307 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum307 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39324, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140222) =
      [(39322, 2), (39323, 2), (39324, 2)])

/-- Fully split scalar CSR row 140223, above 472027. -/
theorem row_140223 : ordinaryPi (FullData.A.row (140223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472027) := ⟨Elkies28.K28Q054.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140223 : Fin 149155) 472027
    Elkies28.K28Q054.datum310.translatedRoot Elkies28.K28Q054.datum311.translatedRoot Elkies28.K28Q054.datum312.translatedRoot
    Elkies28.K28Q054.datum310.exponent Elkies28.K28Q054.datum311.exponent Elkies28.K28Q054.datum312.exponent
    Elkies28.K28Q054.datum310.root Elkies28.K28Q054.datum311.root Elkies28.K28Q054.datum312.root
    39327 39328 39329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum310 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum310 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum311 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum311 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum312 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum312 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140223) =
      [(39327, 2), (39328, 2), (39329, 2)])

/-- Fully split scalar CSR row 140224, above 472051. -/
theorem row_140224 : ordinaryPi (FullData.A.row (140224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472051) := ⟨Elkies28.K28Q054.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140224 : Fin 149155) 472051
    Elkies28.K28Q054.datum313.translatedRoot Elkies28.K28Q054.datum314.translatedRoot Elkies28.K28Q054.datum315.translatedRoot
    Elkies28.K28Q054.datum313.exponent Elkies28.K28Q054.datum314.exponent Elkies28.K28Q054.datum315.exponent
    Elkies28.K28Q054.datum313.root Elkies28.K28Q054.datum314.root Elkies28.K28Q054.datum315.root
    39330 39331 39332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum313 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum313 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum314 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum314 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum314 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum315 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum315 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum315 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140224) =
      [(39330, 2), (39331, 2), (39332, 2)])

/-- Fully split scalar CSR row 140225, above 472111. -/
theorem row_140225 : ordinaryPi (FullData.A.row (140225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472111) := ⟨Elkies28.K28Q054.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140225 : Fin 149155) 472111
    Elkies28.K28Q054.datum317.translatedRoot Elkies28.K28Q054.datum318.translatedRoot Elkies28.K28Q054.datum319.translatedRoot
    Elkies28.K28Q054.datum317.exponent Elkies28.K28Q054.datum318.exponent Elkies28.K28Q054.datum319.exponent
    Elkies28.K28Q054.datum317.root Elkies28.K28Q054.datum318.root Elkies28.K28Q054.datum319.root
    39334 39335 39336
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum317 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum317 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum318 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum318 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum319 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum319 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39336, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140225) =
      [(39334, 2), (39335, 2), (39336, 2)])

/-- Fully split scalar CSR row 140226, above 472127. -/
theorem row_140226 : ordinaryPi (FullData.A.row (140226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472127) := ⟨Elkies28.K28Q054.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140226 : Fin 149155) 472127
    Elkies28.K28Q054.datum321.translatedRoot Elkies28.K28Q054.datum322.translatedRoot Elkies28.K28Q054.datum323.translatedRoot
    Elkies28.K28Q054.datum321.exponent Elkies28.K28Q054.datum322.exponent Elkies28.K28Q054.datum323.exponent
    Elkies28.K28Q054.datum321.root Elkies28.K28Q054.datum322.root Elkies28.K28Q054.datum323.root
    39338 39339 39340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum321 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum321 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum322 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum322 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum323 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum323 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum323 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140226) =
      [(39338, 2), (39339, 2), (39340, 2)])

/-- Fully split scalar CSR row 140227, above 472133. -/
theorem row_140227 : ordinaryPi (FullData.A.row (140227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472133) := ⟨Elkies28.K28Q054.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140227 : Fin 149155) 472133
    Elkies28.K28Q054.datum324.translatedRoot Elkies28.K28Q054.datum325.translatedRoot Elkies28.K28Q054.datum326.translatedRoot
    Elkies28.K28Q054.datum324.exponent Elkies28.K28Q054.datum325.exponent Elkies28.K28Q054.datum326.exponent
    Elkies28.K28Q054.datum324.root Elkies28.K28Q054.datum325.root Elkies28.K28Q054.datum326.root
    39341 39342 39343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum324 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum324 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum325 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum325 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum326 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum326 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140227) =
      [(39341, 2), (39342, 2), (39343, 2)])

/-- Fully split scalar CSR row 140228, above 472289. -/
theorem row_140228 : ordinaryPi (FullData.A.row (140228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472289) := ⟨Elkies28.K28Q054.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140228 : Fin 149155) 472289
    Elkies28.K28Q054.datum337.translatedRoot Elkies28.K28Q054.datum338.translatedRoot Elkies28.K28Q054.datum339.translatedRoot
    Elkies28.K28Q054.datum337.exponent Elkies28.K28Q054.datum338.exponent Elkies28.K28Q054.datum339.exponent
    Elkies28.K28Q054.datum337.root Elkies28.K28Q054.datum338.root Elkies28.K28Q054.datum339.root
    39354 39355 39356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum337 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum337 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum337 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum338 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum338 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum339 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum339 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum339 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140228) =
      [(39354, 2), (39355, 2), (39356, 2)])

/-- Fully split scalar CSR row 140229, above 472301. -/
theorem row_140229 : ordinaryPi (FullData.A.row (140229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472301) := ⟨Elkies28.K28Q054.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140229 : Fin 149155) 472301
    Elkies28.K28Q054.datum340.translatedRoot Elkies28.K28Q054.datum341.translatedRoot Elkies28.K28Q054.datum342.translatedRoot
    Elkies28.K28Q054.datum340.exponent Elkies28.K28Q054.datum341.exponent Elkies28.K28Q054.datum342.exponent
    Elkies28.K28Q054.datum340.root Elkies28.K28Q054.datum341.root Elkies28.K28Q054.datum342.root
    39357 39358 39359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum340 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum340 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum341 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum341 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum342 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum342 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140229) =
      [(39357, 2), (39358, 2), (39359, 2)])

/-- Fully split scalar CSR row 140230, above 472309. -/
theorem row_140230 : ordinaryPi (FullData.A.row (140230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472309) := ⟨Elkies28.K28Q054.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140230 : Fin 149155) 472309
    Elkies28.K28Q054.datum343.translatedRoot Elkies28.K28Q054.datum344.translatedRoot Elkies28.K28Q054.datum345.translatedRoot
    Elkies28.K28Q054.datum343.exponent Elkies28.K28Q054.datum344.exponent Elkies28.K28Q054.datum345.exponent
    Elkies28.K28Q054.datum343.root Elkies28.K28Q054.datum344.root Elkies28.K28Q054.datum345.root
    39360 39361 39362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum343 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum343 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum343 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum344 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum344 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum344 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum345 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum345 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140230) =
      [(39360, 2), (39361, 2), (39362, 2)])

/-- Fully split scalar CSR row 140231, above 472349. -/
theorem row_140231 : ordinaryPi (FullData.A.row (140231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472349) := ⟨Elkies28.K28Q054.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140231 : Fin 149155) 472349
    Elkies28.K28Q054.datum347.translatedRoot Elkies28.K28Q054.datum348.translatedRoot Elkies28.K28Q054.datum349.translatedRoot
    Elkies28.K28Q054.datum347.exponent Elkies28.K28Q054.datum348.exponent Elkies28.K28Q054.datum349.exponent
    Elkies28.K28Q054.datum347.root Elkies28.K28Q054.datum348.root Elkies28.K28Q054.datum349.root
    39364 39365 39366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum347 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum347 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum347 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum348 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum348 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum349 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum349 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140231) =
      [(39364, 2), (39365, 2), (39366, 2)])

/-- Fully split scalar CSR row 140232, above 472393. -/
theorem row_140232 : ordinaryPi (FullData.A.row (140232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472393) := ⟨Elkies28.K28Q054.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140232 : Fin 149155) 472393
    Elkies28.K28Q054.datum352.translatedRoot Elkies28.K28Q054.datum353.translatedRoot Elkies28.K28Q054.datum354.translatedRoot
    Elkies28.K28Q054.datum352.exponent Elkies28.K28Q054.datum353.exponent Elkies28.K28Q054.datum354.exponent
    Elkies28.K28Q054.datum352.root Elkies28.K28Q054.datum353.root Elkies28.K28Q054.datum354.root
    39369 39370 39371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum352 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum352 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum352 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum353 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum353 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum354 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum354 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140232) =
      [(39369, 2), (39370, 2), (39371, 2)])

/-- Fully split scalar CSR row 140233, above 472457. -/
theorem row_140233 : ordinaryPi (FullData.A.row (140233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472457) := ⟨Elkies28.K28Q054.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140233 : Fin 149155) 472457
    Elkies28.K28Q054.datum356.translatedRoot Elkies28.K28Q054.datum357.translatedRoot Elkies28.K28Q054.datum358.translatedRoot
    Elkies28.K28Q054.datum356.exponent Elkies28.K28Q054.datum357.exponent Elkies28.K28Q054.datum358.exponent
    Elkies28.K28Q054.datum356.root Elkies28.K28Q054.datum357.root Elkies28.K28Q054.datum358.root
    39373 39374 39375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum356 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum356 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum356 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum357 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum357 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum357 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum358 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum358 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum358 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140233) =
      [(39373, 2), (39374, 2), (39375, 2)])

/-- Fully split scalar CSR row 140234, above 472597. -/
theorem row_140234 : ordinaryPi (FullData.A.row (140234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472597) := ⟨Elkies28.K28Q054.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140234 : Fin 149155) 472597
    Elkies28.K28Q054.datum364.translatedRoot Elkies28.K28Q054.datum365.translatedRoot Elkies28.K28Q054.datum366.translatedRoot
    Elkies28.K28Q054.datum364.exponent Elkies28.K28Q054.datum365.exponent Elkies28.K28Q054.datum366.exponent
    Elkies28.K28Q054.datum364.root Elkies28.K28Q054.datum365.root Elkies28.K28Q054.datum366.root
    39381 39382 39383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum364 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum364 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum365 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum365 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum366 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum366 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140234) =
      [(39381, 2), (39382, 2), (39383, 2)])

/-- Fully split scalar CSR row 140235, above 472711. -/
theorem row_140235 : ordinaryPi (FullData.A.row (140235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472711) := ⟨Elkies28.K28Q054.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140235 : Fin 149155) 472711
    Elkies28.K28Q054.datum372.translatedRoot Elkies28.K28Q054.datum373.translatedRoot Elkies28.K28Q054.datum374.translatedRoot
    Elkies28.K28Q054.datum372.exponent Elkies28.K28Q054.datum373.exponent Elkies28.K28Q054.datum374.exponent
    Elkies28.K28Q054.datum372.root Elkies28.K28Q054.datum373.root Elkies28.K28Q054.datum374.root
    39389 39390 39391
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum372 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum372 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum372 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum373 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum373 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum373 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum374 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum374 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum374 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39391, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140235) =
      [(39389, 2), (39390, 2), (39391, 2)])

/-- Fully split scalar CSR row 140236, above 472763. -/
theorem row_140236 : ordinaryPi (FullData.A.row (140236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472763) := ⟨Elkies28.K28Q054.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140236 : Fin 149155) 472763
    Elkies28.K28Q054.datum376.translatedRoot Elkies28.K28Q054.datum377.translatedRoot Elkies28.K28Q054.datum378.translatedRoot
    Elkies28.K28Q054.datum376.exponent Elkies28.K28Q054.datum377.exponent Elkies28.K28Q054.datum378.exponent
    Elkies28.K28Q054.datum376.root Elkies28.K28Q054.datum377.root Elkies28.K28Q054.datum378.root
    39393 39394 39395
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum376 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum376 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum376 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum377 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum377 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum377 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum378 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum378 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum378 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39395, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140236) =
      [(39393, 2), (39394, 2), (39395, 2)])

/-- Fully split scalar CSR row 140237, above 472847. -/
theorem row_140237 : ordinaryPi (FullData.A.row (140237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472847) := ⟨Elkies28.K28Q054.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140237 : Fin 149155) 472847
    Elkies28.K28Q054.datum382.translatedRoot Elkies28.K28Q054.datum383.translatedRoot Elkies28.K28Q054.datum384.translatedRoot
    Elkies28.K28Q054.datum382.exponent Elkies28.K28Q054.datum383.exponent Elkies28.K28Q054.datum384.exponent
    Elkies28.K28Q054.datum382.root Elkies28.K28Q054.datum383.root Elkies28.K28Q054.datum384.root
    39399 39400 39401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum382 ∈ Elkies28.K28C196.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum382 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum382 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum383 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum383 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum383 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum384 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum384 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140237) =
      [(39399, 2), (39400, 2), (39401, 2)])

/-- Fully split scalar CSR row 140238, above 472993. -/
theorem row_140238 : ordinaryPi (FullData.A.row (140238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 472993) := ⟨Elkies28.K28Q054.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140238 : Fin 149155) 472993
    Elkies28.K28Q054.datum389.translatedRoot Elkies28.K28Q054.datum390.translatedRoot Elkies28.K28Q054.datum391.translatedRoot
    Elkies28.K28Q054.datum389.exponent Elkies28.K28Q054.datum390.exponent Elkies28.K28Q054.datum391.exponent
    Elkies28.K28Q054.datum389.root Elkies28.K28Q054.datum390.root Elkies28.K28Q054.datum391.root
    39406 39407 39408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum389 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum389 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum390 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum390 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum391 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum391 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140238) =
      [(39406, 2), (39407, 2), (39408, 2)])

/-- Fully split scalar CSR row 140239, above 473147. -/
theorem row_140239 : ordinaryPi (FullData.A.row (140239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 473147) := ⟨Elkies28.K28Q054.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140239 : Fin 149155) 473147
    Elkies28.K28Q054.datum398.translatedRoot Elkies28.K28Q054.datum399.translatedRoot Elkies28.K28Q055.datum000.translatedRoot
    Elkies28.K28Q054.datum398.exponent Elkies28.K28Q054.datum399.exponent Elkies28.K28Q055.datum000.exponent
    Elkies28.K28Q054.datum398.root Elkies28.K28Q054.datum399.root Elkies28.K28Q055.datum000.root
    39415 39416 39417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum398 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum398 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum398 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum399 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum399 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum399 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum000 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum000 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum000 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140239) =
      [(39415, 2), (39416, 2), (39417, 2)])

/-- Fully split scalar CSR row 140240, above 473167. -/
theorem row_140240 : ordinaryPi (FullData.A.row (140240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 473167) := ⟨Elkies28.K28Q055.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140240 : Fin 149155) 473167
    Elkies28.K28Q055.datum002.translatedRoot Elkies28.K28Q055.datum003.translatedRoot Elkies28.K28Q055.datum004.translatedRoot
    Elkies28.K28Q055.datum002.exponent Elkies28.K28Q055.datum003.exponent Elkies28.K28Q055.datum004.exponent
    Elkies28.K28Q055.datum002.root Elkies28.K28Q055.datum003.root Elkies28.K28Q055.datum004.root
    39419 39420 39421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum002 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum002 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum003 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum003 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum004 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum004 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum004 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140240) =
      [(39419, 2), (39420, 2), (39421, 2)])

/-- Fully split scalar CSR row 140241, above 473293. -/
theorem row_140241 : ordinaryPi (FullData.A.row (140241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 473293) := ⟨Elkies28.K28Q055.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140241 : Fin 149155) 473293
    Elkies28.K28Q055.datum014.translatedRoot Elkies28.K28Q055.datum015.translatedRoot Elkies28.K28Q055.datum016.translatedRoot
    Elkies28.K28Q055.datum014.exponent Elkies28.K28Q055.datum015.exponent Elkies28.K28Q055.datum016.exponent
    Elkies28.K28Q055.datum014.root Elkies28.K28Q055.datum015.root Elkies28.K28Q055.datum016.root
    39431 39432 39433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum014 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum014 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum014 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum015 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum015 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum015 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum016 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum016 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum016 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140241) =
      [(39431, 2), (39432, 2), (39433, 2)])

/-- Fully split scalar CSR row 140242, above 473351. -/
theorem row_140242 : ordinaryPi (FullData.A.row (140242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 473351) := ⟨Elkies28.K28Q055.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140242 : Fin 149155) 473351
    Elkies28.K28Q055.datum018.translatedRoot Elkies28.K28Q055.datum019.translatedRoot Elkies28.K28Q055.datum020.translatedRoot
    Elkies28.K28Q055.datum018.exponent Elkies28.K28Q055.datum019.exponent Elkies28.K28Q055.datum020.exponent
    Elkies28.K28Q055.datum018.root Elkies28.K28Q055.datum019.root Elkies28.K28Q055.datum020.root
    39435 39436 39437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum018 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum018 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum019 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum019 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum020 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum020 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140242) =
      [(39435, 2), (39436, 2), (39437, 2)])

/-- Fully split scalar CSR row 140243, above 473443. -/
theorem row_140243 : ordinaryPi (FullData.A.row (140243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 473443) := ⟨Elkies28.K28Q055.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140243 : Fin 149155) 473443
    Elkies28.K28Q055.datum023.translatedRoot Elkies28.K28Q055.datum024.translatedRoot Elkies28.K28Q055.datum025.translatedRoot
    Elkies28.K28Q055.datum023.exponent Elkies28.K28Q055.datum024.exponent Elkies28.K28Q055.datum025.exponent
    Elkies28.K28Q055.datum023.root Elkies28.K28Q055.datum024.root Elkies28.K28Q055.datum025.root
    39440 39441 39442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum023 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum023 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum024 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum024 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum024 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum025 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum025 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum025 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140243) =
      [(39440, 2), (39441, 2), (39442, 2)])

/-- Fully split scalar CSR row 140244, above 473647. -/
theorem row_140244 : ordinaryPi (FullData.A.row (140244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 473647) := ⟨Elkies28.K28Q055.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140244 : Fin 149155) 473647
    Elkies28.K28Q055.datum039.translatedRoot Elkies28.K28Q055.datum040.translatedRoot Elkies28.K28Q055.datum041.translatedRoot
    Elkies28.K28Q055.datum039.exponent Elkies28.K28Q055.datum040.exponent Elkies28.K28Q055.datum041.exponent
    Elkies28.K28Q055.datum039.root Elkies28.K28Q055.datum040.root Elkies28.K28Q055.datum041.root
    39456 39457 39458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum039 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum039 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum039 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum040 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum040 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum041 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum041 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140244) =
      [(39456, 2), (39457, 2), (39458, 2)])

/-- Fully split scalar CSR row 140245, above 474101. -/
theorem row_140245 : ordinaryPi (FullData.A.row (140245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474101) := ⟨Elkies28.K28Q055.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140245 : Fin 149155) 474101
    Elkies28.K28Q055.datum059.translatedRoot Elkies28.K28Q055.datum060.translatedRoot Elkies28.K28Q055.datum061.translatedRoot
    Elkies28.K28Q055.datum059.exponent Elkies28.K28Q055.datum060.exponent Elkies28.K28Q055.datum061.exponent
    Elkies28.K28Q055.datum059.root Elkies28.K28Q055.datum060.root Elkies28.K28Q055.datum061.root
    39476 39477 39478
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum059 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum059 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum059 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum060 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum060 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum060 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum061 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum061 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum061 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39478, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140245) =
      [(39476, 2), (39477, 2), (39478, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
