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
/-- Fully split scalar CSR row 140246, above 474211. -/
theorem row_140246 : ordinaryPi (FullData.A.row (140246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474211) := ⟨Elkies28.K28Q055.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140246 : Fin 149155) 474211
    Elkies28.K28Q055.datum067.translatedRoot Elkies28.K28Q055.datum068.translatedRoot Elkies28.K28Q055.datum069.translatedRoot
    Elkies28.K28Q055.datum067.exponent Elkies28.K28Q055.datum068.exponent Elkies28.K28Q055.datum069.exponent
    Elkies28.K28Q055.datum067.root Elkies28.K28Q055.datum068.root Elkies28.K28Q055.datum069.root
    39484 39485 39486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum067 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum067 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum068 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum068 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum069 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum069 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140246) =
      [(39484, 2), (39485, 2), (39486, 2)])

/-- Fully split scalar CSR row 140247, above 474343. -/
theorem row_140247 : ordinaryPi (FullData.A.row (140247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474343) := ⟨Elkies28.K28Q055.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140247 : Fin 149155) 474343
    Elkies28.K28Q055.datum073.translatedRoot Elkies28.K28Q055.datum074.translatedRoot Elkies28.K28Q055.datum075.translatedRoot
    Elkies28.K28Q055.datum073.exponent Elkies28.K28Q055.datum074.exponent Elkies28.K28Q055.datum075.exponent
    Elkies28.K28Q055.datum073.root Elkies28.K28Q055.datum074.root Elkies28.K28Q055.datum075.root
    39490 39491 39492
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum073 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum073 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum074 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum074 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum075 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum075 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum075 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39492, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140247) =
      [(39490, 2), (39491, 2), (39492, 2)])

/-- Fully split scalar CSR row 140248, above 474413. -/
theorem row_140248 : ordinaryPi (FullData.A.row (140248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474413) := ⟨Elkies28.K28Q055.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140248 : Fin 149155) 474413
    Elkies28.K28Q055.datum081.translatedRoot Elkies28.K28Q055.datum082.translatedRoot Elkies28.K28Q055.datum083.translatedRoot
    Elkies28.K28Q055.datum081.exponent Elkies28.K28Q055.datum082.exponent Elkies28.K28Q055.datum083.exponent
    Elkies28.K28Q055.datum081.root Elkies28.K28Q055.datum082.root Elkies28.K28Q055.datum083.root
    39498 39499 39500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum081 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum081 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum081 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum082 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum082 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum082 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum083 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum083 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140248) =
      [(39498, 2), (39499, 2), (39500, 2)])

/-- Fully split scalar CSR row 140249, above 474503. -/
theorem row_140249 : ordinaryPi (FullData.A.row (140249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474503) := ⟨Elkies28.K28Q055.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140249 : Fin 149155) 474503
    Elkies28.K28Q055.datum087.translatedRoot Elkies28.K28Q055.datum088.translatedRoot Elkies28.K28Q055.datum089.translatedRoot
    Elkies28.K28Q055.datum087.exponent Elkies28.K28Q055.datum088.exponent Elkies28.K28Q055.datum089.exponent
    Elkies28.K28Q055.datum087.root Elkies28.K28Q055.datum088.root Elkies28.K28Q055.datum089.root
    39504 39505 39506
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum087 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum087 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum088 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum088 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum088 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum089 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum089 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum089 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39506, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140249) =
      [(39504, 2), (39505, 2), (39506, 2)])

/-- Fully split scalar CSR row 140250, above 474533. -/
theorem row_140250 : ordinaryPi (FullData.A.row (140250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474533) := ⟨Elkies28.K28Q055.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140250 : Fin 149155) 474533
    Elkies28.K28Q055.datum090.translatedRoot Elkies28.K28Q055.datum091.translatedRoot Elkies28.K28Q055.datum092.translatedRoot
    Elkies28.K28Q055.datum090.exponent Elkies28.K28Q055.datum091.exponent Elkies28.K28Q055.datum092.exponent
    Elkies28.K28Q055.datum090.root Elkies28.K28Q055.datum091.root Elkies28.K28Q055.datum092.root
    39507 39508 39509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum090 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum090 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum090 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum091 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum091 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum092 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum092 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140250) =
      [(39507, 2), (39508, 2), (39509, 2)])

/-- Fully split scalar CSR row 140251, above 474629. -/
theorem row_140251 : ordinaryPi (FullData.A.row (140251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474629) := ⟨Elkies28.K28Q055.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140251 : Fin 149155) 474629
    Elkies28.K28Q055.datum096.translatedRoot Elkies28.K28Q055.datum097.translatedRoot Elkies28.K28Q055.datum098.translatedRoot
    Elkies28.K28Q055.datum096.exponent Elkies28.K28Q055.datum097.exponent Elkies28.K28Q055.datum098.exponent
    Elkies28.K28Q055.datum096.root Elkies28.K28Q055.datum097.root Elkies28.K28Q055.datum098.root
    39513 39514 39515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum096 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum096 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum097 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum097 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum098 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum098 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140251) =
      [(39513, 2), (39514, 2), (39515, 2)])

/-- Fully split scalar CSR row 140252, above 474647. -/
theorem row_140252 : ordinaryPi (FullData.A.row (140252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474647) := ⟨Elkies28.K28Q055.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140252 : Fin 149155) 474647
    Elkies28.K28Q055.datum099.translatedRoot Elkies28.K28Q055.datum100.translatedRoot Elkies28.K28Q055.datum101.translatedRoot
    Elkies28.K28Q055.datum099.exponent Elkies28.K28Q055.datum100.exponent Elkies28.K28Q055.datum101.exponent
    Elkies28.K28Q055.datum099.root Elkies28.K28Q055.datum100.root Elkies28.K28Q055.datum101.root
    39516 39517 39518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum099 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum099 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum100 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum100 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum101 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum101 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140252) =
      [(39516, 2), (39517, 2), (39518, 2)])

/-- Fully split scalar CSR row 140253, above 474667. -/
theorem row_140253 : ordinaryPi (FullData.A.row (140253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474667) := ⟨Elkies28.K28Q055.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140253 : Fin 149155) 474667
    Elkies28.K28Q055.datum103.translatedRoot Elkies28.K28Q055.datum104.translatedRoot Elkies28.K28Q055.datum105.translatedRoot
    Elkies28.K28Q055.datum103.exponent Elkies28.K28Q055.datum104.exponent Elkies28.K28Q055.datum105.exponent
    Elkies28.K28Q055.datum103.root Elkies28.K28Q055.datum104.root Elkies28.K28Q055.datum105.root
    39520 39521 39522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum103 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum103 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum104 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum104 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum104 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum105 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum105 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140253) =
      [(39520, 2), (39521, 2), (39522, 2)])

/-- Fully split scalar CSR row 140254, above 474709. -/
theorem row_140254 : ordinaryPi (FullData.A.row (140254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474709) := ⟨Elkies28.K28Q055.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140254 : Fin 149155) 474709
    Elkies28.K28Q055.datum108.translatedRoot Elkies28.K28Q055.datum109.translatedRoot Elkies28.K28Q055.datum110.translatedRoot
    Elkies28.K28Q055.datum108.exponent Elkies28.K28Q055.datum109.exponent Elkies28.K28Q055.datum110.exponent
    Elkies28.K28Q055.datum108.root Elkies28.K28Q055.datum109.root Elkies28.K28Q055.datum110.root
    39525 39526 39527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum108 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum108 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum109 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum109 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum109 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum110 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum110 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140254) =
      [(39525, 2), (39526, 2), (39527, 2)])

/-- Fully split scalar CSR row 140255, above 474811. -/
theorem row_140255 : ordinaryPi (FullData.A.row (140255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474811) := ⟨Elkies28.K28Q055.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140255 : Fin 149155) 474811
    Elkies28.K28Q055.datum115.translatedRoot Elkies28.K28Q055.datum116.translatedRoot Elkies28.K28Q055.datum117.translatedRoot
    Elkies28.K28Q055.datum115.exponent Elkies28.K28Q055.datum116.exponent Elkies28.K28Q055.datum117.exponent
    Elkies28.K28Q055.datum115.root Elkies28.K28Q055.datum116.root Elkies28.K28Q055.datum117.root
    39532 39533 39534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum115 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum115 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum116 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum116 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum117 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum117 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140255) =
      [(39532, 2), (39533, 2), (39534, 2)])

/-- Fully split scalar CSR row 140256, above 474839. -/
theorem row_140256 : ordinaryPi (FullData.A.row (140256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474839) := ⟨Elkies28.K28Q055.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140256 : Fin 149155) 474839
    Elkies28.K28Q055.datum118.translatedRoot Elkies28.K28Q055.datum119.translatedRoot Elkies28.K28Q055.datum120.translatedRoot
    Elkies28.K28Q055.datum118.exponent Elkies28.K28Q055.datum119.exponent Elkies28.K28Q055.datum120.exponent
    Elkies28.K28Q055.datum118.root Elkies28.K28Q055.datum119.root Elkies28.K28Q055.datum120.root
    39535 39536 39537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum118 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum118 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum119 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum119 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum120 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum120 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140256) =
      [(39535, 2), (39536, 2), (39537, 2)])

/-- Fully split scalar CSR row 140257, above 474959. -/
theorem row_140257 : ordinaryPi (FullData.A.row (140257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 474959) := ⟨Elkies28.K28Q055.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140257 : Fin 149155) 474959
    Elkies28.K28Q055.datum128.translatedRoot Elkies28.K28Q055.datum129.translatedRoot Elkies28.K28Q055.datum130.translatedRoot
    Elkies28.K28Q055.datum128.exponent Elkies28.K28Q055.datum129.exponent Elkies28.K28Q055.datum130.exponent
    Elkies28.K28Q055.datum128.root Elkies28.K28Q055.datum129.root Elkies28.K28Q055.datum130.root
    39545 39546 39547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum128 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum128 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum129 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum129 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum130 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum130 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140257) =
      [(39545, 2), (39546, 2), (39547, 2)])

/-- Fully split scalar CSR row 140258, above 475073. -/
theorem row_140258 : ordinaryPi (FullData.A.row (140258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475073) := ⟨Elkies28.K28Q055.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140258 : Fin 149155) 475073
    Elkies28.K28Q055.datum134.translatedRoot Elkies28.K28Q055.datum135.translatedRoot Elkies28.K28Q055.datum136.translatedRoot
    Elkies28.K28Q055.datum134.exponent Elkies28.K28Q055.datum135.exponent Elkies28.K28Q055.datum136.exponent
    Elkies28.K28Q055.datum134.root Elkies28.K28Q055.datum135.root Elkies28.K28Q055.datum136.root
    39551 39552 39553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum134 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum134 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum135 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum135 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum136 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum136 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140258) =
      [(39551, 2), (39552, 2), (39553, 2)])

/-- Fully split scalar CSR row 140259, above 475091. -/
theorem row_140259 : ordinaryPi (FullData.A.row (140259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475091) := ⟨Elkies28.K28Q055.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140259 : Fin 149155) 475091
    Elkies28.K28Q055.datum138.translatedRoot Elkies28.K28Q055.datum139.translatedRoot Elkies28.K28Q055.datum140.translatedRoot
    Elkies28.K28Q055.datum138.exponent Elkies28.K28Q055.datum139.exponent Elkies28.K28Q055.datum140.exponent
    Elkies28.K28Q055.datum138.root Elkies28.K28Q055.datum139.root Elkies28.K28Q055.datum140.root
    39555 39556 39557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum138 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum138 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum138 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum139 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum139 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum139 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum140 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum140 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum140 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140259) =
      [(39555, 2), (39556, 2), (39557, 2)])

/-- Fully split scalar CSR row 140260, above 475141. -/
theorem row_140260 : ordinaryPi (FullData.A.row (140260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475141) := ⟨Elkies28.K28Q055.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140260 : Fin 149155) 475141
    Elkies28.K28Q055.datum144.translatedRoot Elkies28.K28Q055.datum145.translatedRoot Elkies28.K28Q055.datum146.translatedRoot
    Elkies28.K28Q055.datum144.exponent Elkies28.K28Q055.datum145.exponent Elkies28.K28Q055.datum146.exponent
    Elkies28.K28Q055.datum144.root Elkies28.K28Q055.datum145.root Elkies28.K28Q055.datum146.root
    39561 39562 39563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum144 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum144 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum144 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum145 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum145 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum145 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum146 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum146 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum146 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140260) =
      [(39561, 2), (39562, 2), (39563, 2)])

/-- Fully split scalar CSR row 140261, above 475147. -/
theorem row_140261 : ordinaryPi (FullData.A.row (140261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475147) := ⟨Elkies28.K28Q055.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140261 : Fin 149155) 475147
    Elkies28.K28Q055.datum147.translatedRoot Elkies28.K28Q055.datum148.translatedRoot Elkies28.K28Q055.datum149.translatedRoot
    Elkies28.K28Q055.datum147.exponent Elkies28.K28Q055.datum148.exponent Elkies28.K28Q055.datum149.exponent
    Elkies28.K28Q055.datum147.root Elkies28.K28Q055.datum148.root Elkies28.K28Q055.datum149.root
    39564 39565 39566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum147 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum147 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum147 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum148 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum148 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum149 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum149 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140261) =
      [(39564, 2), (39565, 2), (39566, 2)])

/-- Fully split scalar CSR row 140262, above 475159. -/
theorem row_140262 : ordinaryPi (FullData.A.row (140262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475159) := ⟨Elkies28.K28Q055.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140262 : Fin 149155) 475159
    Elkies28.K28Q055.datum151.translatedRoot Elkies28.K28Q055.datum152.translatedRoot Elkies28.K28Q055.datum153.translatedRoot
    Elkies28.K28Q055.datum151.exponent Elkies28.K28Q055.datum152.exponent Elkies28.K28Q055.datum153.exponent
    Elkies28.K28Q055.datum151.root Elkies28.K28Q055.datum152.root Elkies28.K28Q055.datum153.root
    39568 39569 39570
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum151 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum151 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum151 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum152 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum152 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum152 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum153 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum153 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum153 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39570, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140262) =
      [(39568, 2), (39569, 2), (39570, 2)])

/-- Fully split scalar CSR row 140263, above 475169. -/
theorem row_140263 : ordinaryPi (FullData.A.row (140263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475169) := ⟨Elkies28.K28Q055.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140263 : Fin 149155) 475169
    Elkies28.K28Q055.datum154.translatedRoot Elkies28.K28Q055.datum155.translatedRoot Elkies28.K28Q055.datum156.translatedRoot
    Elkies28.K28Q055.datum154.exponent Elkies28.K28Q055.datum155.exponent Elkies28.K28Q055.datum156.exponent
    Elkies28.K28Q055.datum154.root Elkies28.K28Q055.datum155.root Elkies28.K28Q055.datum156.root
    39571 39572 39573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum154 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum154 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum154 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum155 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum155 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum156 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum156 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140263) =
      [(39571, 2), (39572, 2), (39573, 2)])

/-- Fully split scalar CSR row 140264, above 475271. -/
theorem row_140264 : ordinaryPi (FullData.A.row (140264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475271) := ⟨Elkies28.K28Q055.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140264 : Fin 149155) 475271
    Elkies28.K28Q055.datum160.translatedRoot Elkies28.K28Q055.datum161.translatedRoot Elkies28.K28Q055.datum162.translatedRoot
    Elkies28.K28Q055.datum160.exponent Elkies28.K28Q055.datum161.exponent Elkies28.K28Q055.datum162.exponent
    Elkies28.K28Q055.datum160.root Elkies28.K28Q055.datum161.root Elkies28.K28Q055.datum162.root
    39577 39578 39579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum160 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum160 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum161 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum161 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum162 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum162 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140264) =
      [(39577, 2), (39578, 2), (39579, 2)])

/-- Fully split scalar CSR row 140265, above 475369. -/
theorem row_140265 : ordinaryPi (FullData.A.row (140265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475369) := ⟨Elkies28.K28Q055.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140265 : Fin 149155) 475369
    Elkies28.K28Q055.datum169.translatedRoot Elkies28.K28Q055.datum170.translatedRoot Elkies28.K28Q055.datum171.translatedRoot
    Elkies28.K28Q055.datum169.exponent Elkies28.K28Q055.datum170.exponent Elkies28.K28Q055.datum171.exponent
    Elkies28.K28Q055.datum169.root Elkies28.K28Q055.datum170.root Elkies28.K28Q055.datum171.root
    39586 39587 39588
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum169 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum169 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum170 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum170 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum171 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum171 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum171 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39588, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140265) =
      [(39586, 2), (39587, 2), (39588, 2)])

/-- Fully split scalar CSR row 140266, above 475549. -/
theorem row_140266 : ordinaryPi (FullData.A.row (140266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475549) := ⟨Elkies28.K28Q055.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140266 : Fin 149155) 475549
    Elkies28.K28Q055.datum180.translatedRoot Elkies28.K28Q055.datum181.translatedRoot Elkies28.K28Q055.datum182.translatedRoot
    Elkies28.K28Q055.datum180.exponent Elkies28.K28Q055.datum181.exponent Elkies28.K28Q055.datum182.exponent
    Elkies28.K28Q055.datum180.root Elkies28.K28Q055.datum181.root Elkies28.K28Q055.datum182.root
    39597 39598 39599
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum180 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum180 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum181 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum181 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum181 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum182 ∈ Elkies28.K28C197.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum182 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum182 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39599, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140266) =
      [(39597, 2), (39598, 2), (39599, 2)])

/-- Fully split scalar CSR row 140267, above 475613. -/
theorem row_140267 : ordinaryPi (FullData.A.row (140267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475613) := ⟨Elkies28.K28Q055.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140267 : Fin 149155) 475613
    Elkies28.K28Q055.datum184.translatedRoot Elkies28.K28Q055.datum185.translatedRoot Elkies28.K28Q055.datum186.translatedRoot
    Elkies28.K28Q055.datum184.exponent Elkies28.K28Q055.datum185.exponent Elkies28.K28Q055.datum186.exponent
    Elkies28.K28Q055.datum184.root Elkies28.K28Q055.datum185.root Elkies28.K28Q055.datum186.root
    39601 39602 39603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum184 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum184 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum184 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum185 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum185 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum185 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum186 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum186 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum186 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140267) =
      [(39601, 2), (39602, 2), (39603, 2)])

/-- Fully split scalar CSR row 140268, above 475649. -/
theorem row_140268 : ordinaryPi (FullData.A.row (140268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475649) := ⟨Elkies28.K28Q055.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140268 : Fin 149155) 475649
    Elkies28.K28Q055.datum188.translatedRoot Elkies28.K28Q055.datum189.translatedRoot Elkies28.K28Q055.datum190.translatedRoot
    Elkies28.K28Q055.datum188.exponent Elkies28.K28Q055.datum189.exponent Elkies28.K28Q055.datum190.exponent
    Elkies28.K28Q055.datum188.root Elkies28.K28Q055.datum189.root Elkies28.K28Q055.datum190.root
    39605 39606 39607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum188 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum188 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum189 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum189 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum190 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum190 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140268) =
      [(39605, 2), (39606, 2), (39607, 2)])

/-- Fully split scalar CSR row 140269, above 475691. -/
theorem row_140269 : ordinaryPi (FullData.A.row (140269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475691) := ⟨Elkies28.K28Q055.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140269 : Fin 149155) 475691
    Elkies28.K28Q055.datum193.translatedRoot Elkies28.K28Q055.datum194.translatedRoot Elkies28.K28Q055.datum195.translatedRoot
    Elkies28.K28Q055.datum193.exponent Elkies28.K28Q055.datum194.exponent Elkies28.K28Q055.datum195.exponent
    Elkies28.K28Q055.datum193.root Elkies28.K28Q055.datum194.root Elkies28.K28Q055.datum195.root
    39610 39611 39612
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum193 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum193 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum193 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum194 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum194 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum195 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum195 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39612, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140269) =
      [(39610, 2), (39611, 2), (39612, 2)])

/-- Fully split scalar CSR row 140270, above 475693. -/
theorem row_140270 : ordinaryPi (FullData.A.row (140270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475693) := ⟨Elkies28.K28Q055.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140270 : Fin 149155) 475693
    Elkies28.K28Q055.datum196.translatedRoot Elkies28.K28Q055.datum197.translatedRoot Elkies28.K28Q055.datum198.translatedRoot
    Elkies28.K28Q055.datum196.exponent Elkies28.K28Q055.datum197.exponent Elkies28.K28Q055.datum198.exponent
    Elkies28.K28Q055.datum196.root Elkies28.K28Q055.datum197.root Elkies28.K28Q055.datum198.root
    39613 39614 39615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum196 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum196 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum197 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum197 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum197 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum198 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum198 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum198 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140270) =
      [(39613, 2), (39614, 2), (39615, 2)])

/-- Fully split scalar CSR row 140271, above 475753. -/
theorem row_140271 : ordinaryPi (FullData.A.row (140271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475753) := ⟨Elkies28.K28Q055.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140271 : Fin 149155) 475753
    Elkies28.K28Q055.datum201.translatedRoot Elkies28.K28Q055.datum202.translatedRoot Elkies28.K28Q055.datum203.translatedRoot
    Elkies28.K28Q055.datum201.exponent Elkies28.K28Q055.datum202.exponent Elkies28.K28Q055.datum203.exponent
    Elkies28.K28Q055.datum201.root Elkies28.K28Q055.datum202.root Elkies28.K28Q055.datum203.root
    39618 39619 39620
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum201 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum201 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum201 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum202 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum202 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum203 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum203 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39620, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140271) =
      [(39618, 2), (39619, 2), (39620, 2)])

/-- Fully split scalar CSR row 140272, above 475759. -/
theorem row_140272 : ordinaryPi (FullData.A.row (140272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475759) := ⟨Elkies28.K28Q055.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140272 : Fin 149155) 475759
    Elkies28.K28Q055.datum204.translatedRoot Elkies28.K28Q055.datum205.translatedRoot Elkies28.K28Q055.datum206.translatedRoot
    Elkies28.K28Q055.datum204.exponent Elkies28.K28Q055.datum205.exponent Elkies28.K28Q055.datum206.exponent
    Elkies28.K28Q055.datum204.root Elkies28.K28Q055.datum205.root Elkies28.K28Q055.datum206.root
    39621 39622 39623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum204 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum204 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum205 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum205 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum206 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum206 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140272) =
      [(39621, 2), (39622, 2), (39623, 2)])

/-- Fully split scalar CSR row 140273, above 475763. -/
theorem row_140273 : ordinaryPi (FullData.A.row (140273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475763) := ⟨Elkies28.K28Q055.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140273 : Fin 149155) 475763
    Elkies28.K28Q055.datum207.translatedRoot Elkies28.K28Q055.datum208.translatedRoot Elkies28.K28Q055.datum209.translatedRoot
    Elkies28.K28Q055.datum207.exponent Elkies28.K28Q055.datum208.exponent Elkies28.K28Q055.datum209.exponent
    Elkies28.K28Q055.datum207.root Elkies28.K28Q055.datum208.root Elkies28.K28Q055.datum209.root
    39624 39625 39626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum207 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum207 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum208 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum208 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum209 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum209 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140273) =
      [(39624, 2), (39625, 2), (39626, 2)])

/-- Fully split scalar CSR row 140274, above 475793. -/
theorem row_140274 : ordinaryPi (FullData.A.row (140274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475793) := ⟨Elkies28.K28Q055.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140274 : Fin 149155) 475793
    Elkies28.K28Q055.datum210.translatedRoot Elkies28.K28Q055.datum211.translatedRoot Elkies28.K28Q055.datum212.translatedRoot
    Elkies28.K28Q055.datum210.exponent Elkies28.K28Q055.datum211.exponent Elkies28.K28Q055.datum212.exponent
    Elkies28.K28Q055.datum210.root Elkies28.K28Q055.datum211.root Elkies28.K28Q055.datum212.root
    39627 39628 39629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum210 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum210 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum211 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum211 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum212 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum212 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum212 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140274) =
      [(39627, 2), (39628, 2), (39629, 2)])

/-- Fully split scalar CSR row 140275, above 475831. -/
theorem row_140275 : ordinaryPi (FullData.A.row (140275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475831) := ⟨Elkies28.K28Q055.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140275 : Fin 149155) 475831
    Elkies28.K28Q055.datum214.translatedRoot Elkies28.K28Q055.datum215.translatedRoot Elkies28.K28Q055.datum216.translatedRoot
    Elkies28.K28Q055.datum214.exponent Elkies28.K28Q055.datum215.exponent Elkies28.K28Q055.datum216.exponent
    Elkies28.K28Q055.datum214.root Elkies28.K28Q055.datum215.root Elkies28.K28Q055.datum216.root
    39631 39632 39633
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum214 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum214 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum215 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum215 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum216 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum216 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39633, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140275) =
      [(39631, 2), (39632, 2), (39633, 2)])

/-- Fully split scalar CSR row 140276, above 475841. -/
theorem row_140276 : ordinaryPi (FullData.A.row (140276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475841) := ⟨Elkies28.K28Q055.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140276 : Fin 149155) 475841
    Elkies28.K28Q055.datum217.translatedRoot Elkies28.K28Q055.datum218.translatedRoot Elkies28.K28Q055.datum219.translatedRoot
    Elkies28.K28Q055.datum217.exponent Elkies28.K28Q055.datum218.exponent Elkies28.K28Q055.datum219.exponent
    Elkies28.K28Q055.datum217.root Elkies28.K28Q055.datum218.root Elkies28.K28Q055.datum219.root
    39634 39635 39636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum217 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum217 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum218 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum218 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum219 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum219 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140276) =
      [(39634, 2), (39635, 2), (39636, 2)])

/-- Fully split scalar CSR row 140277, above 475889. -/
theorem row_140277 : ordinaryPi (FullData.A.row (140277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 475889) := ⟨Elkies28.K28Q055.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140277 : Fin 149155) 475889
    Elkies28.K28Q055.datum223.translatedRoot Elkies28.K28Q055.datum224.translatedRoot Elkies28.K28Q055.datum225.translatedRoot
    Elkies28.K28Q055.datum223.exponent Elkies28.K28Q055.datum224.exponent Elkies28.K28Q055.datum225.exponent
    Elkies28.K28Q055.datum223.root Elkies28.K28Q055.datum224.root Elkies28.K28Q055.datum225.root
    39640 39641 39642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum223 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum223 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum223 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum224 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum224 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum225 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum225 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140277) =
      [(39640, 2), (39641, 2), (39642, 2)])

/-- Fully split scalar CSR row 140278, above 476101. -/
theorem row_140278 : ordinaryPi (FullData.A.row (140278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 476101) := ⟨Elkies28.K28Q055.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140278 : Fin 149155) 476101
    Elkies28.K28Q055.datum235.translatedRoot Elkies28.K28Q055.datum236.translatedRoot Elkies28.K28Q055.datum237.translatedRoot
    Elkies28.K28Q055.datum235.exponent Elkies28.K28Q055.datum236.exponent Elkies28.K28Q055.datum237.exponent
    Elkies28.K28Q055.datum235.root Elkies28.K28Q055.datum236.root Elkies28.K28Q055.datum237.root
    39652 39653 39654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum235 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum235 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum235 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum236 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum236 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum237 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum237 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140278) =
      [(39652, 2), (39653, 2), (39654, 2)])

/-- Fully split scalar CSR row 140279, above 476423. -/
theorem row_140279 : ordinaryPi (FullData.A.row (140279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 476423) := ⟨Elkies28.K28Q055.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140279 : Fin 149155) 476423
    Elkies28.K28Q055.datum253.translatedRoot Elkies28.K28Q055.datum254.translatedRoot Elkies28.K28Q055.datum255.translatedRoot
    Elkies28.K28Q055.datum253.exponent Elkies28.K28Q055.datum254.exponent Elkies28.K28Q055.datum255.exponent
    Elkies28.K28Q055.datum253.root Elkies28.K28Q055.datum254.root Elkies28.K28Q055.datum255.root
    39670 39671 39672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum253 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum253 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum253 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum254 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum254 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum255 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum255 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140279) =
      [(39670, 2), (39671, 2), (39672, 2)])

/-- Fully split scalar CSR row 140280, above 476477. -/
theorem row_140280 : ordinaryPi (FullData.A.row (140280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 476477) := ⟨Elkies28.K28Q055.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140280 : Fin 149155) 476477
    Elkies28.K28Q055.datum257.translatedRoot Elkies28.K28Q055.datum258.translatedRoot Elkies28.K28Q055.datum259.translatedRoot
    Elkies28.K28Q055.datum257.exponent Elkies28.K28Q055.datum258.exponent Elkies28.K28Q055.datum259.exponent
    Elkies28.K28Q055.datum257.root Elkies28.K28Q055.datum258.root Elkies28.K28Q055.datum259.root
    39674 39675 39676
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum257 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum257 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum258 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum258 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum259 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum259 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum259 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39676, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140280) =
      [(39674, 2), (39675, 2), (39676, 2)])

/-- Fully split scalar CSR row 140281, above 476591. -/
theorem row_140281 : ordinaryPi (FullData.A.row (140281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 476591) := ⟨Elkies28.K28Q055.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140281 : Fin 149155) 476591
    Elkies28.K28Q055.datum264.translatedRoot Elkies28.K28Q055.datum265.translatedRoot Elkies28.K28Q055.datum266.translatedRoot
    Elkies28.K28Q055.datum264.exponent Elkies28.K28Q055.datum265.exponent Elkies28.K28Q055.datum266.exponent
    Elkies28.K28Q055.datum264.root Elkies28.K28Q055.datum265.root Elkies28.K28Q055.datum266.root
    39681 39682 39683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum264 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum264 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum264 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum265 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum265 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum265 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum266 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum266 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140281) =
      [(39681, 2), (39682, 2), (39683, 2)])

/-- Fully split scalar CSR row 140282, above 476611. -/
theorem row_140282 : ordinaryPi (FullData.A.row (140282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 476611) := ⟨Elkies28.K28Q055.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140282 : Fin 149155) 476611
    Elkies28.K28Q055.datum269.translatedRoot Elkies28.K28Q055.datum270.translatedRoot Elkies28.K28Q055.datum271.translatedRoot
    Elkies28.K28Q055.datum269.exponent Elkies28.K28Q055.datum270.exponent Elkies28.K28Q055.datum271.exponent
    Elkies28.K28Q055.datum269.root Elkies28.K28Q055.datum270.root Elkies28.K28Q055.datum271.root
    39686 39687 39688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum269 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum269 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum270 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum270 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum270 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum271 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum271 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum271 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140282) =
      [(39686, 2), (39687, 2), (39688, 2)])

/-- Fully split scalar CSR row 140283, above 476701. -/
theorem row_140283 : ordinaryPi (FullData.A.row (140283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 476701) := ⟨Elkies28.K28Q055.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140283 : Fin 149155) 476701
    Elkies28.K28Q055.datum276.translatedRoot Elkies28.K28Q055.datum277.translatedRoot Elkies28.K28Q055.datum278.translatedRoot
    Elkies28.K28Q055.datum276.exponent Elkies28.K28Q055.datum277.exponent Elkies28.K28Q055.datum278.exponent
    Elkies28.K28Q055.datum276.root Elkies28.K28Q055.datum277.root Elkies28.K28Q055.datum278.root
    39693 39694 39695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum276 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum276 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum277 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum277 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum277 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum278 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum278 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum278 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140283) =
      [(39693, 2), (39694, 2), (39695, 2)])

/-- Fully split scalar CSR row 140284, above 476737. -/
theorem row_140284 : ordinaryPi (FullData.A.row (140284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 476737) := ⟨Elkies28.K28Q055.datum280.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140284 : Fin 149155) 476737
    Elkies28.K28Q055.datum280.translatedRoot Elkies28.K28Q055.datum281.translatedRoot Elkies28.K28Q055.datum282.translatedRoot
    Elkies28.K28Q055.datum280.exponent Elkies28.K28Q055.datum281.exponent Elkies28.K28Q055.datum282.exponent
    Elkies28.K28Q055.datum280.root Elkies28.K28Q055.datum281.root Elkies28.K28Q055.datum282.root
    39697 39698 39699
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum280 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum280 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum280 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum281 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum281 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum281 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum282 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum282 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum282 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39699, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140284) =
      [(39697, 2), (39698, 2), (39699, 2)])

/-- Fully split scalar CSR row 140285, above 476753. -/
theorem row_140285 : ordinaryPi (FullData.A.row (140285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 476753) := ⟨Elkies28.K28Q055.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140285 : Fin 149155) 476753
    Elkies28.K28Q055.datum283.translatedRoot Elkies28.K28Q055.datum284.translatedRoot Elkies28.K28Q055.datum285.translatedRoot
    Elkies28.K28Q055.datum283.exponent Elkies28.K28Q055.datum284.exponent Elkies28.K28Q055.datum285.exponent
    Elkies28.K28Q055.datum283.root Elkies28.K28Q055.datum284.root Elkies28.K28Q055.datum285.root
    39700 39701 39702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum283 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum283 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum283 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum284 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum284 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum285 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum285 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum285 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140285) =
      [(39700, 2), (39701, 2), (39702, 2)])

/-- Fully split scalar CSR row 140286, above 476911. -/
theorem row_140286 : ordinaryPi (FullData.A.row (140286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 476911) := ⟨Elkies28.K28Q055.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140286 : Fin 149155) 476911
    Elkies28.K28Q055.datum291.translatedRoot Elkies28.K28Q055.datum292.translatedRoot Elkies28.K28Q055.datum293.translatedRoot
    Elkies28.K28Q055.datum291.exponent Elkies28.K28Q055.datum292.exponent Elkies28.K28Q055.datum293.exponent
    Elkies28.K28Q055.datum291.root Elkies28.K28Q055.datum292.root Elkies28.K28Q055.datum293.root
    39708 39709 39710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum291 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum291 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum292 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum292 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum293 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum293 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140286) =
      [(39708, 2), (39709, 2), (39710, 2)])

/-- Fully split scalar CSR row 140287, above 477149. -/
theorem row_140287 : ordinaryPi (FullData.A.row (140287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477149) := ⟨Elkies28.K28Q055.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140287 : Fin 149155) 477149
    Elkies28.K28Q055.datum301.translatedRoot Elkies28.K28Q055.datum302.translatedRoot Elkies28.K28Q055.datum303.translatedRoot
    Elkies28.K28Q055.datum301.exponent Elkies28.K28Q055.datum302.exponent Elkies28.K28Q055.datum303.exponent
    Elkies28.K28Q055.datum301.root Elkies28.K28Q055.datum302.root Elkies28.K28Q055.datum303.root
    39718 39719 39720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum301 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum301 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum302 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum302 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum302 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum303 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum303 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum303 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140287) =
      [(39718, 2), (39719, 2), (39720, 2)])

/-- Fully split scalar CSR row 140288, above 477329. -/
theorem row_140288 : ordinaryPi (FullData.A.row (140288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477329) := ⟨Elkies28.K28Q055.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140288 : Fin 149155) 477329
    Elkies28.K28Q055.datum311.translatedRoot Elkies28.K28Q055.datum312.translatedRoot Elkies28.K28Q055.datum313.translatedRoot
    Elkies28.K28Q055.datum311.exponent Elkies28.K28Q055.datum312.exponent Elkies28.K28Q055.datum313.exponent
    Elkies28.K28Q055.datum311.root Elkies28.K28Q055.datum312.root Elkies28.K28Q055.datum313.root
    39728 39729 39730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum311 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum311 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum312 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum312 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum313 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum313 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140288) =
      [(39728, 2), (39729, 2), (39730, 2)])

/-- Fully split scalar CSR row 140289, above 477359. -/
theorem row_140289 : ordinaryPi (FullData.A.row (140289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477359) := ⟨Elkies28.K28Q055.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140289 : Fin 149155) 477359
    Elkies28.K28Q055.datum315.translatedRoot Elkies28.K28Q055.datum316.translatedRoot Elkies28.K28Q055.datum317.translatedRoot
    Elkies28.K28Q055.datum315.exponent Elkies28.K28Q055.datum316.exponent Elkies28.K28Q055.datum317.exponent
    Elkies28.K28Q055.datum315.root Elkies28.K28Q055.datum316.root Elkies28.K28Q055.datum317.root
    39732 39733 39734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum315 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum315 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum315 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum316 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum316 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum317 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum317 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140289) =
      [(39732, 2), (39733, 2), (39734, 2)])

/-- Fully split scalar CSR row 140290, above 477409. -/
theorem row_140290 : ordinaryPi (FullData.A.row (140290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477409) := ⟨Elkies28.K28Q055.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140290 : Fin 149155) 477409
    Elkies28.K28Q055.datum318.translatedRoot Elkies28.K28Q055.datum319.translatedRoot Elkies28.K28Q055.datum320.translatedRoot
    Elkies28.K28Q055.datum318.exponent Elkies28.K28Q055.datum319.exponent Elkies28.K28Q055.datum320.exponent
    Elkies28.K28Q055.datum318.root Elkies28.K28Q055.datum319.root Elkies28.K28Q055.datum320.root
    39735 39736 39737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum318 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum318 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum319 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum319 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum320 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum320 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140290) =
      [(39735, 2), (39736, 2), (39737, 2)])

/-- Fully split scalar CSR row 140291, above 477511. -/
theorem row_140291 : ordinaryPi (FullData.A.row (140291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477511) := ⟨Elkies28.K28Q055.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140291 : Fin 149155) 477511
    Elkies28.K28Q055.datum324.translatedRoot Elkies28.K28Q055.datum325.translatedRoot Elkies28.K28Q055.datum326.translatedRoot
    Elkies28.K28Q055.datum324.exponent Elkies28.K28Q055.datum325.exponent Elkies28.K28Q055.datum326.exponent
    Elkies28.K28Q055.datum324.root Elkies28.K28Q055.datum325.root Elkies28.K28Q055.datum326.root
    39741 39742 39743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum324 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum324 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum325 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum325 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum326 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum326 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140291) =
      [(39741, 2), (39742, 2), (39743, 2)])

/-- Fully split scalar CSR row 140292, above 477517. -/
theorem row_140292 : ordinaryPi (FullData.A.row (140292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477517) := ⟨Elkies28.K28Q055.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140292 : Fin 149155) 477517
    Elkies28.K28Q055.datum327.translatedRoot Elkies28.K28Q055.datum328.translatedRoot Elkies28.K28Q055.datum329.translatedRoot
    Elkies28.K28Q055.datum327.exponent Elkies28.K28Q055.datum328.exponent Elkies28.K28Q055.datum329.exponent
    Elkies28.K28Q055.datum327.root Elkies28.K28Q055.datum328.root Elkies28.K28Q055.datum329.root
    39744 39745 39746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum327 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum327 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum327 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum328 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum328 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum328 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum329 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum329 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum329 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140292) =
      [(39744, 2), (39745, 2), (39746, 2)])

/-- Fully split scalar CSR row 140293, above 477523. -/
theorem row_140293 : ordinaryPi (FullData.A.row (140293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477523) := ⟨Elkies28.K28Q055.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140293 : Fin 149155) 477523
    Elkies28.K28Q055.datum330.translatedRoot Elkies28.K28Q055.datum331.translatedRoot Elkies28.K28Q055.datum332.translatedRoot
    Elkies28.K28Q055.datum330.exponent Elkies28.K28Q055.datum331.exponent Elkies28.K28Q055.datum332.exponent
    Elkies28.K28Q055.datum330.root Elkies28.K28Q055.datum331.root Elkies28.K28Q055.datum332.root
    39747 39748 39749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum330 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum330 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum331 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum331 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum332 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum332 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140293) =
      [(39747, 2), (39748, 2), (39749, 2)])

/-- Fully split scalar CSR row 140294, above 477551. -/
theorem row_140294 : ordinaryPi (FullData.A.row (140294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477551) := ⟨Elkies28.K28Q055.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140294 : Fin 149155) 477551
    Elkies28.K28Q055.datum334.translatedRoot Elkies28.K28Q055.datum335.translatedRoot Elkies28.K28Q055.datum336.translatedRoot
    Elkies28.K28Q055.datum334.exponent Elkies28.K28Q055.datum335.exponent Elkies28.K28Q055.datum336.exponent
    Elkies28.K28Q055.datum334.root Elkies28.K28Q055.datum335.root Elkies28.K28Q055.datum336.root
    39751 39752 39753
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum334 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum334 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum334 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum335 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum335 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum335 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum336 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum336 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum336 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39753, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140294) =
      [(39751, 2), (39752, 2), (39753, 2)])

/-- Fully split scalar CSR row 140295, above 477553. -/
theorem row_140295 : ordinaryPi (FullData.A.row (140295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477553) := ⟨Elkies28.K28Q055.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140295 : Fin 149155) 477553
    Elkies28.K28Q055.datum337.translatedRoot Elkies28.K28Q055.datum338.translatedRoot Elkies28.K28Q055.datum339.translatedRoot
    Elkies28.K28Q055.datum337.exponent Elkies28.K28Q055.datum338.exponent Elkies28.K28Q055.datum339.exponent
    Elkies28.K28Q055.datum337.root Elkies28.K28Q055.datum338.root Elkies28.K28Q055.datum339.root
    39754 39755 39756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum337 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum337 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum337 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum338 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum338 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum339 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum339 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum339 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140295) =
      [(39754, 2), (39755, 2), (39756, 2)])

/-- Fully split scalar CSR row 140296, above 477727. -/
theorem row_140296 : ordinaryPi (FullData.A.row (140296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477727) := ⟨Elkies28.K28Q055.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140296 : Fin 149155) 477727
    Elkies28.K28Q055.datum346.translatedRoot Elkies28.K28Q055.datum347.translatedRoot Elkies28.K28Q055.datum348.translatedRoot
    Elkies28.K28Q055.datum346.exponent Elkies28.K28Q055.datum347.exponent Elkies28.K28Q055.datum348.exponent
    Elkies28.K28Q055.datum346.root Elkies28.K28Q055.datum347.root Elkies28.K28Q055.datum348.root
    39763 39764 39765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum346 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum346 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum346 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum347 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum347 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum347 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum348 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum348 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140296) =
      [(39763, 2), (39764, 2), (39765, 2)])

/-- Fully split scalar CSR row 140297, above 477731. -/
theorem row_140297 : ordinaryPi (FullData.A.row (140297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477731) := ⟨Elkies28.K28Q055.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140297 : Fin 149155) 477731
    Elkies28.K28Q055.datum349.translatedRoot Elkies28.K28Q055.datum350.translatedRoot Elkies28.K28Q055.datum351.translatedRoot
    Elkies28.K28Q055.datum349.exponent Elkies28.K28Q055.datum350.exponent Elkies28.K28Q055.datum351.exponent
    Elkies28.K28Q055.datum349.root Elkies28.K28Q055.datum350.root Elkies28.K28Q055.datum351.root
    39766 39767 39768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum349 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum349 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum350 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum350 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum350 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum351 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum351 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum351 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140297) =
      [(39766, 2), (39767, 2), (39768, 2)])

/-- Fully split scalar CSR row 140298, above 477769. -/
theorem row_140298 : ordinaryPi (FullData.A.row (140298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477769) := ⟨Elkies28.K28Q055.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140298 : Fin 149155) 477769
    Elkies28.K28Q055.datum352.translatedRoot Elkies28.K28Q055.datum353.translatedRoot Elkies28.K28Q055.datum354.translatedRoot
    Elkies28.K28Q055.datum352.exponent Elkies28.K28Q055.datum353.exponent Elkies28.K28Q055.datum354.exponent
    Elkies28.K28Q055.datum352.root Elkies28.K28Q055.datum353.root Elkies28.K28Q055.datum354.root
    39769 39770 39771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum352 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum352 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum352 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum353 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum353 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum354 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum354 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140298) =
      [(39769, 2), (39770, 2), (39771, 2)])

/-- Fully split scalar CSR row 140299, above 477941. -/
theorem row_140299 : ordinaryPi (FullData.A.row (140299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477941) := ⟨Elkies28.K28Q055.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140299 : Fin 149155) 477941
    Elkies28.K28Q055.datum362.translatedRoot Elkies28.K28Q055.datum363.translatedRoot Elkies28.K28Q055.datum364.translatedRoot
    Elkies28.K28Q055.datum362.exponent Elkies28.K28Q055.datum363.exponent Elkies28.K28Q055.datum364.exponent
    Elkies28.K28Q055.datum362.root Elkies28.K28Q055.datum363.root Elkies28.K28Q055.datum364.root
    39779 39780 39781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum362 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum362 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum362 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum363 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum363 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum364 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum364 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140299) =
      [(39779, 2), (39780, 2), (39781, 2)])

/-- Fully split scalar CSR row 140300, above 477973. -/
theorem row_140300 : ordinaryPi (FullData.A.row (140300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477973) := ⟨Elkies28.K28Q055.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140300 : Fin 149155) 477973
    Elkies28.K28Q055.datum365.translatedRoot Elkies28.K28Q055.datum366.translatedRoot Elkies28.K28Q055.datum367.translatedRoot
    Elkies28.K28Q055.datum365.exponent Elkies28.K28Q055.datum366.exponent Elkies28.K28Q055.datum367.exponent
    Elkies28.K28Q055.datum365.root Elkies28.K28Q055.datum366.root Elkies28.K28Q055.datum367.root
    39782 39783 39784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum365 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum365 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum366 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum366 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum367 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum367 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum367 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140300) =
      [(39782, 2), (39783, 2), (39784, 2)])

/-- Fully split scalar CSR row 140301, above 477977. -/
theorem row_140301 : ordinaryPi (FullData.A.row (140301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 477977) := ⟨Elkies28.K28Q055.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140301 : Fin 149155) 477977
    Elkies28.K28Q055.datum368.translatedRoot Elkies28.K28Q055.datum369.translatedRoot Elkies28.K28Q055.datum370.translatedRoot
    Elkies28.K28Q055.datum368.exponent Elkies28.K28Q055.datum369.exponent Elkies28.K28Q055.datum370.exponent
    Elkies28.K28Q055.datum368.root Elkies28.K28Q055.datum369.root Elkies28.K28Q055.datum370.root
    39785 39786 39787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum368 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum368 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum369 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum369 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum370 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum370 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140301) =
      [(39785, 2), (39786, 2), (39787, 2)])

/-- Fully split scalar CSR row 140302, above 478099. -/
theorem row_140302 : ordinaryPi (FullData.A.row (140302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 478099) := ⟨Elkies28.K28Q055.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140302 : Fin 149155) 478099
    Elkies28.K28Q055.datum374.translatedRoot Elkies28.K28Q055.datum375.translatedRoot Elkies28.K28Q055.datum376.translatedRoot
    Elkies28.K28Q055.datum374.exponent Elkies28.K28Q055.datum375.exponent Elkies28.K28Q055.datum376.exponent
    Elkies28.K28Q055.datum374.root Elkies28.K28Q055.datum375.root Elkies28.K28Q055.datum376.root
    39791 39792 39793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum374 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum374 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum374 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum375 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum375 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum376 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum376 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum376 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140302) =
      [(39791, 2), (39792, 2), (39793, 2)])

/-- Fully split scalar CSR row 140303, above 478139. -/
theorem row_140303 : ordinaryPi (FullData.A.row (140303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 478139) := ⟨Elkies28.K28Q055.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140303 : Fin 149155) 478139
    Elkies28.K28Q055.datum378.translatedRoot Elkies28.K28Q055.datum379.translatedRoot Elkies28.K28Q055.datum380.translatedRoot
    Elkies28.K28Q055.datum378.exponent Elkies28.K28Q055.datum379.exponent Elkies28.K28Q055.datum380.exponent
    Elkies28.K28Q055.datum378.root Elkies28.K28Q055.datum379.root Elkies28.K28Q055.datum380.root
    39795 39796 39797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum378 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum378 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum378 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum379 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum379 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum379 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum380 ∈ Elkies28.K28C198.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum380 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum380 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140303) =
      [(39795, 2), (39796, 2), (39797, 2)])

/-- Fully split scalar CSR row 140304, above 478241. -/
theorem row_140304 : ordinaryPi (FullData.A.row (140304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 478241) := ⟨Elkies28.K28Q055.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140304 : Fin 149155) 478241
    Elkies28.K28Q055.datum387.translatedRoot Elkies28.K28Q055.datum388.translatedRoot Elkies28.K28Q055.datum389.translatedRoot
    Elkies28.K28Q055.datum387.exponent Elkies28.K28Q055.datum388.exponent Elkies28.K28Q055.datum389.exponent
    Elkies28.K28Q055.datum387.root Elkies28.K28Q055.datum388.root Elkies28.K28Q055.datum389.root
    39804 39805 39806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum387 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum387 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum387 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum388 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum388 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum388 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum389 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum389 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140304) =
      [(39804, 2), (39805, 2), (39806, 2)])

/-- Fully split scalar CSR row 140305, above 478271. -/
theorem row_140305 : ordinaryPi (FullData.A.row (140305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 478271) := ⟨Elkies28.K28Q055.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140305 : Fin 149155) 478271
    Elkies28.K28Q055.datum391.translatedRoot Elkies28.K28Q055.datum392.translatedRoot Elkies28.K28Q055.datum393.translatedRoot
    Elkies28.K28Q055.datum391.exponent Elkies28.K28Q055.datum392.exponent Elkies28.K28Q055.datum393.exponent
    Elkies28.K28Q055.datum391.root Elkies28.K28Q055.datum392.root Elkies28.K28Q055.datum393.root
    39808 39809 39810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum391 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum391 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum392 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum392 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum392 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum393 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum393 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum393 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140305) =
      [(39808, 2), (39809, 2), (39810, 2)])

/-- Fully split scalar CSR row 140306, above 478459. -/
theorem row_140306 : ordinaryPi (FullData.A.row (140306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 478459) := ⟨Elkies28.K28Q056.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140306 : Fin 149155) 478459
    Elkies28.K28Q056.datum002.translatedRoot Elkies28.K28Q056.datum003.translatedRoot Elkies28.K28Q056.datum004.translatedRoot
    Elkies28.K28Q056.datum002.exponent Elkies28.K28Q056.datum003.exponent Elkies28.K28Q056.datum004.exponent
    Elkies28.K28Q056.datum002.root Elkies28.K28Q056.datum003.root Elkies28.K28Q056.datum004.root
    39819 39820 39821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum002 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum002 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum003 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum003 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum004 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum004 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum004 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140306) =
      [(39819, 2), (39820, 2), (39821, 2)])

/-- Fully split scalar CSR row 140307, above 478697. -/
theorem row_140307 : ordinaryPi (FullData.A.row (140307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 478697) := ⟨Elkies28.K28Q056.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140307 : Fin 149155) 478697
    Elkies28.K28Q056.datum011.translatedRoot Elkies28.K28Q056.datum012.translatedRoot Elkies28.K28Q056.datum013.translatedRoot
    Elkies28.K28Q056.datum011.exponent Elkies28.K28Q056.datum012.exponent Elkies28.K28Q056.datum013.exponent
    Elkies28.K28Q056.datum011.root Elkies28.K28Q056.datum012.root Elkies28.K28Q056.datum013.root
    39828 39829 39830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum011 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum011 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum011 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum012 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum012 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum012 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum013 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum013 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum013 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140307) =
      [(39828, 2), (39829, 2), (39830, 2)])

/-- Fully split scalar CSR row 140308, above 478727. -/
theorem row_140308 : ordinaryPi (FullData.A.row (140308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 478727) := ⟨Elkies28.K28Q056.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140308 : Fin 149155) 478727
    Elkies28.K28Q056.datum015.translatedRoot Elkies28.K28Q056.datum016.translatedRoot Elkies28.K28Q056.datum017.translatedRoot
    Elkies28.K28Q056.datum015.exponent Elkies28.K28Q056.datum016.exponent Elkies28.K28Q056.datum017.exponent
    Elkies28.K28Q056.datum015.root Elkies28.K28Q056.datum016.root Elkies28.K28Q056.datum017.root
    39832 39833 39834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum015 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum015 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum015 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum016 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum016 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum016 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum017 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum017 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum017 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140308) =
      [(39832, 2), (39833, 2), (39834, 2)])

/-- Fully split scalar CSR row 140309, above 478741. -/
theorem row_140309 : ordinaryPi (FullData.A.row (140309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 478741) := ⟨Elkies28.K28Q056.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140309 : Fin 149155) 478741
    Elkies28.K28Q056.datum019.translatedRoot Elkies28.K28Q056.datum020.translatedRoot Elkies28.K28Q056.datum021.translatedRoot
    Elkies28.K28Q056.datum019.exponent Elkies28.K28Q056.datum020.exponent Elkies28.K28Q056.datum021.exponent
    Elkies28.K28Q056.datum019.root Elkies28.K28Q056.datum020.root Elkies28.K28Q056.datum021.root
    39836 39837 39838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum019 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum019 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum020 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum020 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum021 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum021 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum021 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140309) =
      [(39836, 2), (39837, 2), (39838, 2)])

/-- Fully split scalar CSR row 140310, above 478861. -/
theorem row_140310 : ordinaryPi (FullData.A.row (140310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 478861) := ⟨Elkies28.K28Q056.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140310 : Fin 149155) 478861
    Elkies28.K28Q056.datum026.translatedRoot Elkies28.K28Q056.datum027.translatedRoot Elkies28.K28Q056.datum028.translatedRoot
    Elkies28.K28Q056.datum026.exponent Elkies28.K28Q056.datum027.exponent Elkies28.K28Q056.datum028.exponent
    Elkies28.K28Q056.datum026.root Elkies28.K28Q056.datum027.root Elkies28.K28Q056.datum028.root
    39843 39844 39845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum026 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum026 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum026 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum027 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum027 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum027 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum028 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum028 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum028 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140310) =
      [(39843, 2), (39844, 2), (39845, 2)])

/-- Fully split scalar CSR row 140311, above 478901. -/
theorem row_140311 : ordinaryPi (FullData.A.row (140311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 478901) := ⟨Elkies28.K28Q056.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140311 : Fin 149155) 478901
    Elkies28.K28Q056.datum032.translatedRoot Elkies28.K28Q056.datum033.translatedRoot Elkies28.K28Q056.datum034.translatedRoot
    Elkies28.K28Q056.datum032.exponent Elkies28.K28Q056.datum033.exponent Elkies28.K28Q056.datum034.exponent
    Elkies28.K28Q056.datum032.root Elkies28.K28Q056.datum033.root Elkies28.K28Q056.datum034.root
    39849 39850 39851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum032 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum032 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum032 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum033 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum033 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum034 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum034 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum034 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140311) =
      [(39849, 2), (39850, 2), (39851, 2)])

/-- Fully split scalar CSR row 140312, above 478943. -/
theorem row_140312 : ordinaryPi (FullData.A.row (140312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 478943) := ⟨Elkies28.K28Q056.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140312 : Fin 149155) 478943
    Elkies28.K28Q056.datum039.translatedRoot Elkies28.K28Q056.datum040.translatedRoot Elkies28.K28Q056.datum041.translatedRoot
    Elkies28.K28Q056.datum039.exponent Elkies28.K28Q056.datum040.exponent Elkies28.K28Q056.datum041.exponent
    Elkies28.K28Q056.datum039.root Elkies28.K28Q056.datum040.root Elkies28.K28Q056.datum041.root
    39856 39857 39858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum039 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum039 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum039 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum040 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum040 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum041 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum041 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140312) =
      [(39856, 2), (39857, 2), (39858, 2)])

/-- Fully split scalar CSR row 140313, above 478999. -/
theorem row_140313 : ordinaryPi (FullData.A.row (140313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 478999) := ⟨Elkies28.K28Q056.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140313 : Fin 149155) 478999
    Elkies28.K28Q056.datum045.translatedRoot Elkies28.K28Q056.datum046.translatedRoot Elkies28.K28Q056.datum047.translatedRoot
    Elkies28.K28Q056.datum045.exponent Elkies28.K28Q056.datum046.exponent Elkies28.K28Q056.datum047.exponent
    Elkies28.K28Q056.datum045.root Elkies28.K28Q056.datum046.root Elkies28.K28Q056.datum047.root
    39862 39863 39864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum045 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum045 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum045 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum046 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum046 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum047 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum047 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140313) =
      [(39862, 2), (39863, 2), (39864, 2)])

/-- Fully split scalar CSR row 140314, above 479191. -/
theorem row_140314 : ordinaryPi (FullData.A.row (140314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 479191) := ⟨Elkies28.K28Q056.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140314 : Fin 149155) 479191
    Elkies28.K28Q056.datum055.translatedRoot Elkies28.K28Q056.datum056.translatedRoot Elkies28.K28Q056.datum057.translatedRoot
    Elkies28.K28Q056.datum055.exponent Elkies28.K28Q056.datum056.exponent Elkies28.K28Q056.datum057.exponent
    Elkies28.K28Q056.datum055.root Elkies28.K28Q056.datum056.root Elkies28.K28Q056.datum057.root
    39872 39873 39874
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum055 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum055 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum055 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum056 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum056 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum057 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum057 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39874, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140314) =
      [(39872, 2), (39873, 2), (39874, 2)])

/-- Fully split scalar CSR row 140315, above 479299. -/
theorem row_140315 : ordinaryPi (FullData.A.row (140315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 479299) := ⟨Elkies28.K28Q056.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140315 : Fin 149155) 479299
    Elkies28.K28Q056.datum063.translatedRoot Elkies28.K28Q056.datum064.translatedRoot Elkies28.K28Q056.datum065.translatedRoot
    Elkies28.K28Q056.datum063.exponent Elkies28.K28Q056.datum064.exponent Elkies28.K28Q056.datum065.exponent
    Elkies28.K28Q056.datum063.root Elkies28.K28Q056.datum064.root Elkies28.K28Q056.datum065.root
    39880 39881 39882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum063 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum063 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum063 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum064 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum064 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum065 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum065 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140315) =
      [(39880, 2), (39881, 2), (39882, 2)])

/-- Fully split scalar CSR row 140316, above 479309. -/
theorem row_140316 : ordinaryPi (FullData.A.row (140316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 479309) := ⟨Elkies28.K28Q056.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140316 : Fin 149155) 479309
    Elkies28.K28Q056.datum066.translatedRoot Elkies28.K28Q056.datum067.translatedRoot Elkies28.K28Q056.datum068.translatedRoot
    Elkies28.K28Q056.datum066.exponent Elkies28.K28Q056.datum067.exponent Elkies28.K28Q056.datum068.exponent
    Elkies28.K28Q056.datum066.root Elkies28.K28Q056.datum067.root Elkies28.K28Q056.datum068.root
    39883 39884 39885
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum066 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum066 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum067 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum067 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum068 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum068 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39885, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140316) =
      [(39883, 2), (39884, 2), (39885, 2)])

/-- Fully split scalar CSR row 140317, above 479317. -/
theorem row_140317 : ordinaryPi (FullData.A.row (140317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 479317) := ⟨Elkies28.K28Q056.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140317 : Fin 149155) 479317
    Elkies28.K28Q056.datum069.translatedRoot Elkies28.K28Q056.datum070.translatedRoot Elkies28.K28Q056.datum071.translatedRoot
    Elkies28.K28Q056.datum069.exponent Elkies28.K28Q056.datum070.exponent Elkies28.K28Q056.datum071.exponent
    Elkies28.K28Q056.datum069.root Elkies28.K28Q056.datum070.root Elkies28.K28Q056.datum071.root
    39886 39887 39888
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum069 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum069 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum070 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum070 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum070 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum071 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum071 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39888, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140317) =
      [(39886, 2), (39887, 2), (39888, 2)])

/-- Fully split scalar CSR row 140318, above 479371. -/
theorem row_140318 : ordinaryPi (FullData.A.row (140318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 479371) := ⟨Elkies28.K28Q056.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140318 : Fin 149155) 479371
    Elkies28.K28Q056.datum072.translatedRoot Elkies28.K28Q056.datum073.translatedRoot Elkies28.K28Q056.datum074.translatedRoot
    Elkies28.K28Q056.datum072.exponent Elkies28.K28Q056.datum073.exponent Elkies28.K28Q056.datum074.exponent
    Elkies28.K28Q056.datum072.root Elkies28.K28Q056.datum073.root Elkies28.K28Q056.datum074.root
    39889 39890 39891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum072 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum072 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum073 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum073 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum074 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum074 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140318) =
      [(39889, 2), (39890, 2), (39891, 2)])

/-- Fully split scalar CSR row 140319, above 479387. -/
theorem row_140319 : ordinaryPi (FullData.A.row (140319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 479387) := ⟨Elkies28.K28Q056.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140319 : Fin 149155) 479387
    Elkies28.K28Q056.datum076.translatedRoot Elkies28.K28Q056.datum077.translatedRoot Elkies28.K28Q056.datum078.translatedRoot
    Elkies28.K28Q056.datum076.exponent Elkies28.K28Q056.datum077.exponent Elkies28.K28Q056.datum078.exponent
    Elkies28.K28Q056.datum076.root Elkies28.K28Q056.datum077.root Elkies28.K28Q056.datum078.root
    39893 39894 39895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum076 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum076 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum077 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum077 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum078 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum078 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140319) =
      [(39893, 2), (39894, 2), (39895, 2)])

/-- Fully split scalar CSR row 140320, above 479461. -/
theorem row_140320 : ordinaryPi (FullData.A.row (140320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 479461) := ⟨Elkies28.K28Q056.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140320 : Fin 149155) 479461
    Elkies28.K28Q056.datum082.translatedRoot Elkies28.K28Q056.datum083.translatedRoot Elkies28.K28Q056.datum084.translatedRoot
    Elkies28.K28Q056.datum082.exponent Elkies28.K28Q056.datum083.exponent Elkies28.K28Q056.datum084.exponent
    Elkies28.K28Q056.datum082.root Elkies28.K28Q056.datum083.root Elkies28.K28Q056.datum084.root
    39899 39900 39901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum082 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum082 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum082 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum083 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum083 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum084 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum084 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140320) =
      [(39899, 2), (39900, 2), (39901, 2)])

/-- Fully split scalar CSR row 140321, above 479473. -/
theorem row_140321 : ordinaryPi (FullData.A.row (140321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 479473) := ⟨Elkies28.K28Q056.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140321 : Fin 149155) 479473
    Elkies28.K28Q056.datum085.translatedRoot Elkies28.K28Q056.datum086.translatedRoot Elkies28.K28Q056.datum087.translatedRoot
    Elkies28.K28Q056.datum085.exponent Elkies28.K28Q056.datum086.exponent Elkies28.K28Q056.datum087.exponent
    Elkies28.K28Q056.datum085.root Elkies28.K28Q056.datum086.root Elkies28.K28Q056.datum087.root
    39902 39903 39904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum085 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum085 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum086 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum086 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum087 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum087 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140321) =
      [(39902, 2), (39903, 2), (39904, 2)])

/-- Fully split scalar CSR row 140322, above 479543. -/
theorem row_140322 : ordinaryPi (FullData.A.row (140322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 479543) := ⟨Elkies28.K28Q056.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140322 : Fin 149155) 479543
    Elkies28.K28Q056.datum092.translatedRoot Elkies28.K28Q056.datum093.translatedRoot Elkies28.K28Q056.datum094.translatedRoot
    Elkies28.K28Q056.datum092.exponent Elkies28.K28Q056.datum093.exponent Elkies28.K28Q056.datum094.exponent
    Elkies28.K28Q056.datum092.root Elkies28.K28Q056.datum093.root Elkies28.K28Q056.datum094.root
    39909 39910 39911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum092 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum092 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum093 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum093 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum094 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum094 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum094 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140322) =
      [(39909, 2), (39910, 2), (39911, 2)])

/-- Fully split scalar CSR row 140323, above 479599. -/
theorem row_140323 : ordinaryPi (FullData.A.row (140323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 479599) := ⟨Elkies28.K28Q056.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140323 : Fin 149155) 479599
    Elkies28.K28Q056.datum098.translatedRoot Elkies28.K28Q056.datum099.translatedRoot Elkies28.K28Q056.datum100.translatedRoot
    Elkies28.K28Q056.datum098.exponent Elkies28.K28Q056.datum099.exponent Elkies28.K28Q056.datum100.exponent
    Elkies28.K28Q056.datum098.root Elkies28.K28Q056.datum099.root Elkies28.K28Q056.datum100.root
    39915 39916 39917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum098 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum098 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum099 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum099 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum100 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum100 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140323) =
      [(39915, 2), (39916, 2), (39917, 2)])

/-- Fully split scalar CSR row 140324, above 479701. -/
theorem row_140324 : ordinaryPi (FullData.A.row (140324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 479701) := ⟨Elkies28.K28Q056.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140324 : Fin 149155) 479701
    Elkies28.K28Q056.datum103.translatedRoot Elkies28.K28Q056.datum104.translatedRoot Elkies28.K28Q056.datum105.translatedRoot
    Elkies28.K28Q056.datum103.exponent Elkies28.K28Q056.datum104.exponent Elkies28.K28Q056.datum105.exponent
    Elkies28.K28Q056.datum103.root Elkies28.K28Q056.datum104.root Elkies28.K28Q056.datum105.root
    39920 39921 39922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum103 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum103 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum104 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum104 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum104 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum105 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum105 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140324) =
      [(39920, 2), (39921, 2), (39922, 2)])

/-- Fully split scalar CSR row 140325, above 479833. -/
theorem row_140325 : ordinaryPi (FullData.A.row (140325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 479833) := ⟨Elkies28.K28Q056.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140325 : Fin 149155) 479833
    Elkies28.K28Q056.datum113.translatedRoot Elkies28.K28Q056.datum114.translatedRoot Elkies28.K28Q056.datum115.translatedRoot
    Elkies28.K28Q056.datum113.exponent Elkies28.K28Q056.datum114.exponent Elkies28.K28Q056.datum115.exponent
    Elkies28.K28Q056.datum113.root Elkies28.K28Q056.datum114.root Elkies28.K28Q056.datum115.root
    39930 39931 39932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum113 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum113 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum113 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum114 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum114 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum114 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum115 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum115 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140325) =
      [(39930, 2), (39931, 2), (39932, 2)])

/-- Fully split scalar CSR row 140326, above 480169. -/
theorem row_140326 : ordinaryPi (FullData.A.row (140326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 480169) := ⟨Elkies28.K28Q056.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140326 : Fin 149155) 480169
    Elkies28.K28Q056.datum133.translatedRoot Elkies28.K28Q056.datum134.translatedRoot Elkies28.K28Q056.datum135.translatedRoot
    Elkies28.K28Q056.datum133.exponent Elkies28.K28Q056.datum134.exponent Elkies28.K28Q056.datum135.exponent
    Elkies28.K28Q056.datum133.root Elkies28.K28Q056.datum134.root Elkies28.K28Q056.datum135.root
    39950 39951 39952
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum133 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum133 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum134 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum134 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum135 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum135 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39952, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140326) =
      [(39950, 2), (39951, 2), (39952, 2)])

/-- Fully split scalar CSR row 140327, above 480329. -/
theorem row_140327 : ordinaryPi (FullData.A.row (140327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 480329) := ⟨Elkies28.K28Q056.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140327 : Fin 149155) 480329
    Elkies28.K28Q056.datum139.translatedRoot Elkies28.K28Q056.datum140.translatedRoot Elkies28.K28Q056.datum141.translatedRoot
    Elkies28.K28Q056.datum139.exponent Elkies28.K28Q056.datum140.exponent Elkies28.K28Q056.datum141.exponent
    Elkies28.K28Q056.datum139.root Elkies28.K28Q056.datum140.root Elkies28.K28Q056.datum141.root
    39956 39957 39958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum139 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum139 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum139 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum140 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum140 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum140 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum141 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum141 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140327) =
      [(39956, 2), (39957, 2), (39958, 2)])

/-- Fully split scalar CSR row 140328, above 480379. -/
theorem row_140328 : ordinaryPi (FullData.A.row (140328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 480379) := ⟨Elkies28.K28Q056.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140328 : Fin 149155) 480379
    Elkies28.K28Q056.datum146.translatedRoot Elkies28.K28Q056.datum147.translatedRoot Elkies28.K28Q056.datum148.translatedRoot
    Elkies28.K28Q056.datum146.exponent Elkies28.K28Q056.datum147.exponent Elkies28.K28Q056.datum148.exponent
    Elkies28.K28Q056.datum146.root Elkies28.K28Q056.datum147.root Elkies28.K28Q056.datum148.root
    39963 39964 39965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum146 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum146 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum146 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum147 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum147 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum147 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum148 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum148 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140328) =
      [(39963, 2), (39964, 2), (39965, 2)])

/-- Fully split scalar CSR row 140329, above 480383. -/
theorem row_140329 : ordinaryPi (FullData.A.row (140329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 480383) := ⟨Elkies28.K28Q056.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140329 : Fin 149155) 480383
    Elkies28.K28Q056.datum149.translatedRoot Elkies28.K28Q056.datum150.translatedRoot Elkies28.K28Q056.datum151.translatedRoot
    Elkies28.K28Q056.datum149.exponent Elkies28.K28Q056.datum150.exponent Elkies28.K28Q056.datum151.exponent
    Elkies28.K28Q056.datum149.root Elkies28.K28Q056.datum150.root Elkies28.K28Q056.datum151.root
    39966 39967 39968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum149 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum149 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum150 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum150 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum151 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum151 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum151 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140329) =
      [(39966, 2), (39967, 2), (39968, 2)])

/-- Fully split scalar CSR row 140330, above 480461. -/
theorem row_140330 : ordinaryPi (FullData.A.row (140330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 480461) := ⟨Elkies28.K28Q056.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140330 : Fin 149155) 480461
    Elkies28.K28Q056.datum156.translatedRoot Elkies28.K28Q056.datum157.translatedRoot Elkies28.K28Q056.datum158.translatedRoot
    Elkies28.K28Q056.datum156.exponent Elkies28.K28Q056.datum157.exponent Elkies28.K28Q056.datum158.exponent
    Elkies28.K28Q056.datum156.root Elkies28.K28Q056.datum157.root Elkies28.K28Q056.datum158.root
    39973 39974 39975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum156 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum156 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum157 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum157 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum157 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum158 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum158 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum158 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140330) =
      [(39973, 2), (39974, 2), (39975, 2)])

/-- Fully split scalar CSR row 140331, above 480517. -/
theorem row_140331 : ordinaryPi (FullData.A.row (140331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 480517) := ⟨Elkies28.K28Q056.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140331 : Fin 149155) 480517
    Elkies28.K28Q056.datum162.translatedRoot Elkies28.K28Q056.datum163.translatedRoot Elkies28.K28Q056.datum164.translatedRoot
    Elkies28.K28Q056.datum162.exponent Elkies28.K28Q056.datum163.exponent Elkies28.K28Q056.datum164.exponent
    Elkies28.K28Q056.datum162.root Elkies28.K28Q056.datum163.root Elkies28.K28Q056.datum164.root
    39979 39980 39981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum162 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum162 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum163 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum163 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum164 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum164 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum164 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140331) =
      [(39979, 2), (39980, 2), (39981, 2)])

/-- Fully split scalar CSR row 140332, above 480587. -/
theorem row_140332 : ordinaryPi (FullData.A.row (140332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 480587) := ⟨Elkies28.K28Q056.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140332 : Fin 149155) 480587
    Elkies28.K28Q056.datum170.translatedRoot Elkies28.K28Q056.datum171.translatedRoot Elkies28.K28Q056.datum172.translatedRoot
    Elkies28.K28Q056.datum170.exponent Elkies28.K28Q056.datum171.exponent Elkies28.K28Q056.datum172.exponent
    Elkies28.K28Q056.datum170.root Elkies28.K28Q056.datum171.root Elkies28.K28Q056.datum172.root
    39987 39988 39989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum170 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum170 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum171 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum171 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum171 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum172 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum172 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum172 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140332) =
      [(39987, 2), (39988, 2), (39989, 2)])

/-- Fully split scalar CSR row 140333, above 480647. -/
theorem row_140333 : ordinaryPi (FullData.A.row (140333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 480647) := ⟨Elkies28.K28Q056.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140333 : Fin 149155) 480647
    Elkies28.K28Q056.datum173.translatedRoot Elkies28.K28Q056.datum174.translatedRoot Elkies28.K28Q056.datum175.translatedRoot
    Elkies28.K28Q056.datum173.exponent Elkies28.K28Q056.datum174.exponent Elkies28.K28Q056.datum175.exponent
    Elkies28.K28Q056.datum173.root Elkies28.K28Q056.datum174.root Elkies28.K28Q056.datum175.root
    39990 39991 39992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum173 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum173 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum173 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum174 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum174 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum175 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum175 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140333) =
      [(39990, 2), (39991, 2), (39992, 2)])

/-- Fully split scalar CSR row 140334, above 480731. -/
theorem row_140334 : ordinaryPi (FullData.A.row (140334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 480731) := ⟨Elkies28.K28Q056.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140334 : Fin 149155) 480731
    Elkies28.K28Q056.datum178.translatedRoot Elkies28.K28Q056.datum179.translatedRoot Elkies28.K28Q056.datum180.translatedRoot
    Elkies28.K28Q056.datum178.exponent Elkies28.K28Q056.datum179.exponent Elkies28.K28Q056.datum180.exponent
    Elkies28.K28Q056.datum178.root Elkies28.K28Q056.datum179.root Elkies28.K28Q056.datum180.root
    39995 39996 39997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum178 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum178 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum179 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum179 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum180 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum180 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140334) =
      [(39995, 2), (39996, 2), (39997, 2)])

/-- Fully split scalar CSR row 140335, above 480827. -/
theorem row_140335 : ordinaryPi (FullData.A.row (140335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 480827) := ⟨Elkies28.K28Q056.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140335 : Fin 149155) 480827
    Elkies28.K28Q056.datum182.translatedRoot Elkies28.K28Q056.datum183.translatedRoot Elkies28.K28Q056.datum184.translatedRoot
    Elkies28.K28Q056.datum182.exponent Elkies28.K28Q056.datum183.exponent Elkies28.K28Q056.datum184.exponent
    Elkies28.K28Q056.datum182.root Elkies28.K28Q056.datum183.root Elkies28.K28Q056.datum184.root
    39999 40000 40001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum182 ∈ Elkies28.K28C199.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum182 ∈ Elkies28.K28T00N024.rawData := by
        rw [Elkies28.K28T00N024.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum182 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨39999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum183 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum183 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum183 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum184 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum184 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum184 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140335) =
      [(39999, 2), (40000, 2), (40001, 2)])

/-- Fully split scalar CSR row 140336, above 480989. -/
theorem row_140336 : ordinaryPi (FullData.A.row (140336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 480989) := ⟨Elkies28.K28Q056.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140336 : Fin 149155) 480989
    Elkies28.K28Q056.datum193.translatedRoot Elkies28.K28Q056.datum194.translatedRoot Elkies28.K28Q056.datum195.translatedRoot
    Elkies28.K28Q056.datum193.exponent Elkies28.K28Q056.datum194.exponent Elkies28.K28Q056.datum195.exponent
    Elkies28.K28Q056.datum193.root Elkies28.K28Q056.datum194.root Elkies28.K28Q056.datum195.root
    40010 40011 40012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum193 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum193 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum193 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum194 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum194 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum195 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum195 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140336) =
      [(40010, 2), (40011, 2), (40012, 2)])

/-- Fully split scalar CSR row 140337, above 481051. -/
theorem row_140337 : ordinaryPi (FullData.A.row (140337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 481051) := ⟨Elkies28.K28Q056.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140337 : Fin 149155) 481051
    Elkies28.K28Q056.datum201.translatedRoot Elkies28.K28Q056.datum202.translatedRoot Elkies28.K28Q056.datum203.translatedRoot
    Elkies28.K28Q056.datum201.exponent Elkies28.K28Q056.datum202.exponent Elkies28.K28Q056.datum203.exponent
    Elkies28.K28Q056.datum201.root Elkies28.K28Q056.datum202.root Elkies28.K28Q056.datum203.root
    40018 40019 40020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum201 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum201 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum201 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum202 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum202 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum203 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum203 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140337) =
      [(40018, 2), (40019, 2), (40020, 2)])

/-- Fully split scalar CSR row 140338, above 481097. -/
theorem row_140338 : ordinaryPi (FullData.A.row (140338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 481097) := ⟨Elkies28.K28Q056.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140338 : Fin 149155) 481097
    Elkies28.K28Q056.datum205.translatedRoot Elkies28.K28Q056.datum206.translatedRoot Elkies28.K28Q056.datum207.translatedRoot
    Elkies28.K28Q056.datum205.exponent Elkies28.K28Q056.datum206.exponent Elkies28.K28Q056.datum207.exponent
    Elkies28.K28Q056.datum205.root Elkies28.K28Q056.datum206.root Elkies28.K28Q056.datum207.root
    40022 40023 40024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum205 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum205 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum206 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum206 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum207 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum207 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140338) =
      [(40022, 2), (40023, 2), (40024, 2)])

/-- Fully split scalar CSR row 140339, above 481181. -/
theorem row_140339 : ordinaryPi (FullData.A.row (140339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 481181) := ⟨Elkies28.K28Q056.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140339 : Fin 149155) 481181
    Elkies28.K28Q056.datum215.translatedRoot Elkies28.K28Q056.datum216.translatedRoot Elkies28.K28Q056.datum217.translatedRoot
    Elkies28.K28Q056.datum215.exponent Elkies28.K28Q056.datum216.exponent Elkies28.K28Q056.datum217.exponent
    Elkies28.K28Q056.datum215.root Elkies28.K28Q056.datum216.root Elkies28.K28Q056.datum217.root
    40032 40033 40034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum215 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum215 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum216 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum216 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum217 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum217 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140339) =
      [(40032, 2), (40033, 2), (40034, 2)])

/-- Fully split scalar CSR row 140340, above 481231. -/
theorem row_140340 : ordinaryPi (FullData.A.row (140340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 481231) := ⟨Elkies28.K28Q056.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140340 : Fin 149155) 481231
    Elkies28.K28Q056.datum219.translatedRoot Elkies28.K28Q056.datum220.translatedRoot Elkies28.K28Q056.datum221.translatedRoot
    Elkies28.K28Q056.datum219.exponent Elkies28.K28Q056.datum220.exponent Elkies28.K28Q056.datum221.exponent
    Elkies28.K28Q056.datum219.root Elkies28.K28Q056.datum220.root Elkies28.K28Q056.datum221.root
    40036 40037 40038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum219 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum219 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum220 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum220 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum220 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum221 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum221 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum221 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140340) =
      [(40036, 2), (40037, 2), (40038, 2)])

/-- Fully split scalar CSR row 140341, above 481373. -/
theorem row_140341 : ordinaryPi (FullData.A.row (140341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 481373) := ⟨Elkies28.K28Q056.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140341 : Fin 149155) 481373
    Elkies28.K28Q056.datum226.translatedRoot Elkies28.K28Q056.datum227.translatedRoot Elkies28.K28Q056.datum228.translatedRoot
    Elkies28.K28Q056.datum226.exponent Elkies28.K28Q056.datum227.exponent Elkies28.K28Q056.datum228.exponent
    Elkies28.K28Q056.datum226.root Elkies28.K28Q056.datum227.root Elkies28.K28Q056.datum228.root
    40043 40044 40045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum226 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum226 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum227 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum227 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum227 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum228 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum228 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140341) =
      [(40043, 2), (40044, 2), (40045, 2)])

/-- Fully split scalar CSR row 140342, above 481577. -/
theorem row_140342 : ordinaryPi (FullData.A.row (140342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 481577) := ⟨Elkies28.K28Q056.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140342 : Fin 149155) 481577
    Elkies28.K28Q056.datum236.translatedRoot Elkies28.K28Q056.datum237.translatedRoot Elkies28.K28Q056.datum238.translatedRoot
    Elkies28.K28Q056.datum236.exponent Elkies28.K28Q056.datum237.exponent Elkies28.K28Q056.datum238.exponent
    Elkies28.K28Q056.datum236.root Elkies28.K28Q056.datum237.root Elkies28.K28Q056.datum238.root
    40053 40054 40055
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum236 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum236 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum237 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum237 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum238 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum238 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40055, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140342) =
      [(40053, 2), (40054, 2), (40055, 2)])

/-- Fully split scalar CSR row 140343, above 481651. -/
theorem row_140343 : ordinaryPi (FullData.A.row (140343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 481651) := ⟨Elkies28.K28Q056.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140343 : Fin 149155) 481651
    Elkies28.K28Q056.datum242.translatedRoot Elkies28.K28Q056.datum243.translatedRoot Elkies28.K28Q056.datum244.translatedRoot
    Elkies28.K28Q056.datum242.exponent Elkies28.K28Q056.datum243.exponent Elkies28.K28Q056.datum244.exponent
    Elkies28.K28Q056.datum242.root Elkies28.K28Q056.datum243.root Elkies28.K28Q056.datum244.root
    40059 40060 40061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum242 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum242 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum243 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum243 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum244 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum244 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140343) =
      [(40059, 2), (40060, 2), (40061, 2)])

/-- Fully split scalar CSR row 140344, above 481699. -/
theorem row_140344 : ordinaryPi (FullData.A.row (140344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 481699) := ⟨Elkies28.K28Q056.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140344 : Fin 149155) 481699
    Elkies28.K28Q056.datum248.translatedRoot Elkies28.K28Q056.datum249.translatedRoot Elkies28.K28Q056.datum250.translatedRoot
    Elkies28.K28Q056.datum248.exponent Elkies28.K28Q056.datum249.exponent Elkies28.K28Q056.datum250.exponent
    Elkies28.K28Q056.datum248.root Elkies28.K28Q056.datum249.root Elkies28.K28Q056.datum250.root
    40065 40066 40067
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum248 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum248 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum249 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum249 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum250 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum250 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40067, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140344) =
      [(40065, 2), (40066, 2), (40067, 2)])

/-- Fully split scalar CSR row 140345, above 482093. -/
theorem row_140345 : ordinaryPi (FullData.A.row (140345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 482093) := ⟨Elkies28.K28Q056.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140345 : Fin 149155) 482093
    Elkies28.K28Q056.datum264.translatedRoot Elkies28.K28Q056.datum265.translatedRoot Elkies28.K28Q056.datum266.translatedRoot
    Elkies28.K28Q056.datum264.exponent Elkies28.K28Q056.datum265.exponent Elkies28.K28Q056.datum266.exponent
    Elkies28.K28Q056.datum264.root Elkies28.K28Q056.datum265.root Elkies28.K28Q056.datum266.root
    40081 40082 40083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum264 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum264 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum264 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum265 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum265 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum265 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum266 ∈ Elkies28.K28C200.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum266 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q056.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140345) =
      [(40081, 2), (40082, 2), (40083, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
